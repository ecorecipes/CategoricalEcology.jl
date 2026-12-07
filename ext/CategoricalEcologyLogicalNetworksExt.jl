module CategoricalEcologyLogicalNetworksExt

using CategoricalEcology
using CategoricalEcology: OpenPetriCospan, OpenStockFlowCospan, PetriNet,
    apex, check_pinvariant, mass_action_ode, open_petri_cospan, open_stock_flow_cospan
using ACSets: add_part!, nparts
import LogicalEcologicalNetworks as LEN

# ----------------------------------------------------------------------------
# Internal helpers (public LogicalEcologicalNetworks API only)
# ----------------------------------------------------------------------------

function _resolve_ext_inputs(
        inp_names::Vector{Symbol},
        inputs,
        ::Type{T}
    )::Vector{T} where {T <: Real}
    m = length(inp_names)
    m == 0 && return T[]
    if inputs === nothing
        return zeros(T, m)
    elseif inputs isa AbstractVector{<:Real}
        length(inputs) == m || throw(
            ArgumentError(
                "inputs length ($(length(inputs))) must equal number of exogenous inputs ($m)"
            )
        )
        return T[convert(T, x) for x in inputs]
    elseif inputs isa NamedTuple
        known = Set{Symbol}(inp_names)
        for k in keys(inputs)
            k in known || throw(
                ArgumentError("unknown exogenous input :$k (expected subset of $inp_names)")
            )
        end
        return T[
            hasproperty(inputs, u) ? convert(T, getproperty(inputs, u)) : zero(T)
                for u in inp_names
        ]
    elseif inputs isa AbstractDict
        known = Set{Symbol}(inp_names)
        for k in keys(inputs)
            sym = Symbol(k)
            sym in known || throw(
                ArgumentError("unknown exogenous input :$sym (expected subset of $inp_names)")
            )
        end
        out = Vector{T}(undef, m)
        for (i, u) in enumerate(inp_names)
            if haskey(inputs, u)
                out[i] = convert(T, inputs[u])
            elseif haskey(inputs, String(u))
                out[i] = convert(T, inputs[String(u)])
            else
                out[i] = zero(T)
            end
        end
        return out
    end
    throw(
        ArgumentError(
            "inputs must be nothing, AbstractVector{<:Real}, NamedTuple, or AbstractDict; " *
                "got $(typeof(inputs))"
        )
    )
end

function _inputs_eltype(inputs)::DataType
    if inputs === nothing
        return Int
    elseif inputs isa AbstractVector{<:Real}
        return isempty(inputs) ? Int : eltype(inputs)
    elseif inputs isa NamedTuple
        vals = values(inputs)
        isempty(vals) && return Int
        T = typeof(first(vals))
        for v in vals
            T = promote_type(T, typeof(v))
        end
        return T
    elseif inputs isa AbstractDict
        isempty(inputs) && return Int
        T = Int
        for v in values(inputs)
            T = promote_type(T, typeof(v))
        end
        return T
    end
    return Float64
end

function _inv_tau_rates(tau::AbstractVector{T}, n::Int) where {T <: Real}
    length(tau) == n || throw(
        ArgumentError("tau length ($(length(tau))) must equal number of variables ($n)")
    )
    if T <: Integer
        out = Vector{Rational{BigInt}}(undef, n)
        for i in 1:n
            t = tau[i]
            t > 0 || throw(ArgumentError("tau[$i] must be strictly positive, got $t"))
            out[i] = Rational{BigInt}(1, t)
        end
        return out
    elseif T <: Rational
        out = Vector{T}(undef, n)
        for i in 1:n
            t = tau[i]
            t > zero(T) || throw(ArgumentError("tau[$i] must be strictly positive, got $t"))
            out[i] = inv(t)
        end
        return out
    else
        out = Vector{Float64}(undef, n)
        for i in 1:n
            t = Float64(tau[i])
            (isfinite(t) && t > 0.0) ||
                throw(ArgumentError("tau[$i] must be finite and strictly positive, got $(tau[i])"))
            out[i] = inv(t)
        end
        return out
    end
end

# ----------------------------------------------------------------------------
# Clause (DNF / prime-implicant) expansion for `:clause` encoding contrast
# ----------------------------------------------------------------------------

function _clause_contradictory(clause::Vector{Tuple{Symbol, Bool}})::Bool
    seen = Dict{Symbol, Bool}()
    for (sym, pol) in clause
        if haskey(seen, sym) && seen[sym] != pol
            return true
        end
        seen[sym] = pol
    end
    return false
end

function _and_dnf(
        a::Vector{Vector{Tuple{Symbol, Bool}}},
        b::Vector{Vector{Tuple{Symbol, Bool}}}
    )::Vector{Vector{Tuple{Symbol, Bool}}}
    out = Vector{Tuple{Symbol, Bool}}[]
    for ca in a, cb in b
        merged = vcat(ca, cb)
        _clause_contradictory(merged) || push!(out, merged)
    end
    return out
end

function _expr_to_dnf(e::LEN.BooleanExpr, negate::Bool)::Vector{Vector{Tuple{Symbol, Bool}}}
    if e isa LEN.BoolConst
        val = negate ? !e.value : e.value
        return val ? Vector{Tuple{Symbol, Bool}}[Tuple{Symbol, Bool}[]] :
            Vector{Tuple{Symbol, Bool}}[]
    elseif e isa LEN.BoolVar
        return Vector{Tuple{Symbol, Bool}}[Tuple{Symbol, Bool}[(e.name, !negate)]]
    elseif e isa LEN.BoolNot
        return _expr_to_dnf(e.arg, !negate)
    elseif e isa LEN.BoolAnd
        if !negate
            acc = Vector{Tuple{Symbol, Bool}}[Tuple{Symbol, Bool}[]]
            for sub in e.args
                acc = _and_dnf(acc, _expr_to_dnf(sub, false))
            end
            return acc
        else
            out = Vector{Tuple{Symbol, Bool}}[]
            for sub in e.args
                append!(out, _expr_to_dnf(sub, true))
            end
            return out
        end
    elseif e isa LEN.BoolOr
        if !negate
            out = Vector{Tuple{Symbol, Bool}}[]
            for sub in e.args
                append!(out, _expr_to_dnf(sub, false))
            end
            return out
        else
            acc = Vector{Tuple{Symbol, Bool}}[Tuple{Symbol, Bool}[]]
            for sub in e.args
                acc = _and_dnf(acc, _expr_to_dnf(sub, true))
            end
            return acc
        end
    elseif e isa LEN.BoolXor
        if !negate
            # a ⊻ b = (a & !b) | (!a & b)
            p1 = _and_dnf(_expr_to_dnf(e.lhs, false), _expr_to_dnf(e.rhs, true))
            p2 = _and_dnf(_expr_to_dnf(e.lhs, true), _expr_to_dnf(e.rhs, false))
            return vcat(p1, p2)
        else
            # !(a ⊻ b) = (a & b) | (!a & !b)
            p1 = _and_dnf(_expr_to_dnf(e.lhs, false), _expr_to_dnf(e.rhs, false))
            p2 = _and_dnf(_expr_to_dnf(e.lhs, true), _expr_to_dnf(e.rhs, true))
            return vcat(p1, p2)
        end
    end
    throw(ArgumentError("unsupported BooleanExpr node $(typeof(e))"))
end

function _prime_implicants_clauses(
        table::Vector{Bool},
        regs::Vector{Symbol},
        negate::Bool
    )::Vector{Vector{Tuple{Symbol, Bool}}}
    d = length(regs)
    nrows = 1 << d
    current = Tuple{Int, Int}[]
    for mask in 0:(nrows - 1)
        v = negate ? !table[mask + 1] : table[mask + 1]
        v && push!(current, (mask, 0))
    end
    isempty(current) && return Vector{Tuple{Symbol, Bool}}[]
    primes = Tuple{Int, Int}[]
    prime_set = Set{Tuple{Int, Int}}()
    while !isempty(current)
        nc = length(current)
        used = falses(nc)
        next_level = Tuple{Int, Int}[]
        next_set = Set{Tuple{Int, Int}}()
        for i in 1:nc, j in (i + 1):nc
            b1, dc1 = current[i]
            b2, dc2 = current[j]
            dc1 == dc2 || continue
            diff = xor(b1, b2)
            if diff != 0 && (diff & (diff - 1)) == 0
                used[i] = true
                used[j] = true
                cand = (b1 & b2, dc1 | diff)
                if !(cand in next_set)
                    push!(next_set, cand)
                    push!(next_level, cand)
                end
            end
        end
        for i in 1:nc
            if !used[i] && !(current[i] in prime_set)
                push!(prime_set, current[i])
                push!(primes, current[i])
            end
        end
        current = next_level
    end
    clauses = Vector{Tuple{Symbol, Bool}}[]
    for (bits, dc) in primes
        cl = Tuple{Symbol, Bool}[]
        for r in 1:d
            bit_mask = 1 << (r - 1)
            (dc & bit_mask) != 0 && continue
            push!(cl, (regs[r], (bits & bit_mask) != 0))
        end
        push!(clauses, cl)
    end
    return clauses
end

# ----------------------------------------------------------------------------
# 1. to_petri_net (Gaucherel–Pommereau 2019 / Chaouiya complementary places)
# ----------------------------------------------------------------------------

function _to_petri_net_impl(
        bn::LEN.BooleanNetwork;
        encoding::Symbol = :minterm,
        inputs = nothing,
        tau::AbstractVector{<:Real} = ones(Float64, length(bn.variables)),
        name::Union{Nothing, Symbol} = nothing
    )
    encoding in (:minterm, :clause) || throw(
        ArgumentError("encoding must be :minterm or :clause, got :$encoding")
    )
    nv = length(bn.variables)
    ni = length(bn.inputs)
    inv_tau = _inv_tau_rates(tau, nv)
    if inputs !== nothing
        # Validate supplied inputs against bn.inputs without mutating structure
        _resolve_ext_inputs(bn.inputs, inputs, Float64)
    end

    pn = PetriNet{Symbol}()
    off_idx = Dict{Symbol, Int}()
    on_idx = Dict{Symbol, Int}()
    codom_places = Symbol[]
    dom_places = Symbol[]

    for v in bn.variables
        nm_off = Symbol(v, :_off)
        nm_on = Symbol(v, :_on)
        off_idx[v] = add_part!(pn, :S; sname = nm_off)
        on_idx[v] = add_part!(pn, :S; sname = nm_on)
        push!(codom_places, nm_off)
        push!(codom_places, nm_on)
    end
    for u in bn.inputs
        nm_off = Symbol(u, :_off)
        nm_on = Symbol(u, :_on)
        off_idx[u] = add_part!(pn, :S; sname = nm_off)
        on_idx[u] = add_part!(pn, :S; sname = nm_on)
        push!(dom_places, nm_off)
        push!(dom_places, nm_on)
    end

    R = eltype(inv_tau)
    rates = R[]

    if encoding === :minterm
        for i in 1:nv
            v = bn.variables[i]
            rule = bn.rules[i]
            regs = rule.regulators
            d = length(regs)
            nrows = 1 << d
            p_off = off_idx[v]
            p_on = on_idx[v]
            ri = inv_tau[i]
            for mask in 0:(nrows - 1)
                active = rule.table[mask + 1]
                tid = add_part!(
                    pn, :T;
                    tname = Symbol(v, active ? :_act_ : :_deact_, mask)
                )
                push!(rates, ri)
                if active
                    add_part!(pn, :I; it = tid, is = p_off)
                    add_part!(pn, :O; ot = tid, os = p_on)
                else
                    add_part!(pn, :I; it = tid, is = p_on)
                    add_part!(pn, :O; ot = tid, os = p_off)
                end
                for k in 1:d
                    bit = ((mask >> (k - 1)) & 1) == 1
                    cat_p = bit ? on_idx[regs[k]] : off_idx[regs[k]]
                    add_part!(pn, :I; it = tid, is = cat_p)
                    add_part!(pn, :O; ot = tid, os = cat_p)
                end
            end
        end
    else
        for i in 1:nv
            v = bn.variables[i]
            rule = bn.rules[i]
            p_off = off_idx[v]
            p_on = on_idx[v]
            ri = inv_tau[i]
            pos_clauses = rule.expr !== nothing ?
                _expr_to_dnf(rule.expr, false) :
                _prime_implicants_clauses(rule.table, rule.regulators, false)
            neg_clauses = rule.expr !== nothing ?
                _expr_to_dnf(rule.expr, true) :
                _prime_implicants_clauses(rule.table, rule.regulators, true)
            for (ci, cl) in enumerate(pos_clauses)
                tid = add_part!(pn, :T; tname = Symbol(v, :_cact_, ci))
                push!(rates, ri)
                add_part!(pn, :I; it = tid, is = p_off)
                add_part!(pn, :O; ot = tid, os = p_on)
                for (sym, pol) in cl
                    cat_p = pol ? on_idx[sym] : off_idx[sym]
                    add_part!(pn, :I; it = tid, is = cat_p)
                    add_part!(pn, :O; ot = tid, os = cat_p)
                end
            end
            for (ci, cl) in enumerate(neg_clauses)
                tid = add_part!(pn, :T; tname = Symbol(v, :_cdeact_, ci))
                push!(rates, ri)
                add_part!(pn, :I; it = tid, is = p_on)
                add_part!(pn, :O; ot = tid, os = p_off)
                for (sym, pol) in cl
                    cat_p = pol ? on_idx[sym] : off_idx[sym]
                    add_part!(pn, :I; it = tid, is = cat_p)
                    add_part!(pn, :O; ot = tid, os = cat_p)
                end
            end
        end
    end

    cospan_name = if name !== nothing
        name
    elseif isempty(bn.name)
        Symbol(:boolean_petri_, encoding)
    else
        Symbol(replace(bn.name, r"[^A-Za-z0-9_]+" => "_"))
    end
    return open_petri_cospan(
        pn, dom_places, codom_places;
        rates = rates, name = cospan_name, raw = bn
    )
end

function _to_petri_net_impl(x; kwargs...)
    throw(
        ArgumentError(
            "to_petri_net expects a LogicalEcologicalNetworks.BooleanNetwork, got $(typeof(x))"
        )
    )
end

# ----------------------------------------------------------------------------
# 2. check_boolecube_petri_commutation (MassAction ∘ F_Petri^minterm = BooleCube)
# ----------------------------------------------------------------------------

function _default_commutation_points(nv::Int)::Tuple{Vector{Vector{Rational{BigInt}}}, Vector{Vector{Bool}}}
    interior = Vector{Rational{BigInt}}[
        fill(Rational{BigInt}(1, 2), nv),
        Rational{BigInt}[Rational{BigInt}(i, nv + 2) for i in 1:nv],
        Rational{BigInt}[Rational{BigInt}(nv + 1 - i, nv + 2) for i in 1:nv],
        Rational{BigInt}[Rational{BigInt}(2 * (i % 3) + 1, 7) for i in 1:nv],
    ]
    verts_bool = Vector{Bool}[]
    if nv <= 6
        for mask in 0:((1 << nv) - 1)
            push!(verts_bool, Bool[((mask >> (i - 1)) & 1) == 1 for i in 1:nv])
        end
    else
        push!(verts_bool, fill(false, nv))
        push!(verts_bool, fill(true, nv))
        for i in 1:nv
            v = fill(false, nv)
            v[i] = true
            push!(verts_bool, v)
        end
        push!(verts_bool, Bool[isodd(i) for i in 1:nv])
        push!(verts_bool, Bool[iseven(i) for i in 1:nv])
    end
    pts = copy(interior)
    for vb in verts_bool
        push!(pts, Rational{BigInt}[b ? one(Rational{BigInt}) : zero(Rational{BigInt}) for b in vb])
    end
    return pts, verts_bool
end

function _check_boolecube_petri_commutation_impl(
        bn::LEN.BooleanNetwork;
        encoding::Symbol = :minterm,
        tau::AbstractVector{<:Real} = ones(Float64, length(bn.variables)),
        inputs = nothing,
        test_points = nothing,
        atol::Real = 1.0e-12
    )
    nv = length(bn.variables)
    ni = length(bn.inputs)
    cospan = _to_petri_net_impl(bn; encoding = encoding, inputs = inputs, tau = tau)
    pn = apex(cospan)
    f_ma = mass_action_ode(pn, cospan.rates)
    bc = LEN.boole_cube(bn; tau = tau)

    # 1. Verify complementary-place P-invariants m_off + m_on for every variable & input
    n_places = nparts(pn, :S)
    pinv_pass = true
    for pair_idx in 1:(nv + ni)
        w = zeros(Int, n_places)
        w[2 * pair_idx - 1] = 1
        w[2 * pair_idx] = 1
        if !check_pinvariant(pn, w; atol = 0).all_pass
            pinv_pass = false
            break
        end
    end

    # 2. Build test points (exact rational interior points + Boolean vertices by default)
    pts_default, verts_bool = _default_commutation_points(nv)
    pts = test_points === nothing ? pts_default : collect(test_points)
    isempty(pts) && throw(ArgumentError("test_points must be non-empty"))

    R_rate = eltype(cospan.rates)
    T_in = _inputs_eltype(inputs)
    T_pt = eltype(first(pts))
    for p in pts
        T_pt = promote_type(T_pt, eltype(p))
    end
    T_raw = promote_type(R_rate, T_in, T_pt)
    T = (T_raw === Bool || T_raw <: Integer) ? Rational{BigInt} : T_raw
    u_vals = _resolve_ext_inputs(bn.inputs, inputs, T)

    max_defect = zero(T)
    m_buf = Vector{T}(undef, n_places)
    for j in 1:ni
        m_buf[2 * nv + 2 * j - 1] = one(T) - u_vals[j]
        m_buf[2 * nv + 2 * j] = u_vals[j]
    end
    for p in pts
        length(p) == nv || throw(
            ArgumentError("test point length ($(length(p))) must equal number of variables ($nv)")
        )
        xp = T[convert(T, v) for v in p]
        for i in 1:nv
            m_buf[2 * i - 1] = one(T) - xp[i]
            m_buf[2 * i] = xp[i]
        end
        dm = f_ma(m_buf)
        bc_dx = LEN.rhs(bc, xp; inputs = inputs)
        for i in 1:nv
            d_on = abs(dm[2 * i] - convert(T, bc_dx[i]))
            d_off = abs(dm[2 * i - 1] + convert(T, bc_dx[i]))
            d_on > max_defect && (max_defect = d_on)
            d_off > max_defect && (max_defect = d_off)
        end
    end

    # 3. Verify Boolean vertex fixed-point correspondence on all checked vertices
    zero_T = zero(T)
    one_T = one(T)
    inputs_are_boolean = true
    for v in u_vals
        if !(v == zero_T || v == one_T)
            inputs_are_boolean = false
            break
        end
    end
    u_bool = inputs_are_boolean ? Bool[v == one_T for v in u_vals] : Bool[]
    vertex_ok = true
    for vb in verts_bool
        xv = T[b ? one_T : zero_T for b in vb]
        for i in 1:nv
            m_buf[2 * i - 1] = one_T - xv[i]
            m_buf[2 * i] = xv[i]
        end
        dm = f_ma(m_buf)
        bc_dx = LEN.rhs(bc, xv; inputs = inputs)
        petri_zero = true
        bc_zero = true
        for i in 1:nv
            abs(dm[2 * i]) <= atol || (petri_zero = false)
            abs(bc_dx[i]) <= atol || (bc_zero = false)
        end
        if inputs_are_boolean
            bool_fp = LEN.evaluate_boolean(bn, vb; inputs = u_bool) == vb
            if !(bool_fp == petri_zero && bool_fp == bc_zero)
                vertex_ok = false
                break
            end
        else
            if petri_zero != bc_zero
                vertex_ok = false
                break
            end
        end
    end

    comm_ok = Bool(max_defect <= atol)
    return (
        all_pass = (comm_ok && pinv_pass && vertex_ok),
        max_defect = max_defect,
        pinvariant_pass = pinv_pass,
        vertex_correspondence_pass = vertex_ok,
        encoding = encoding,
        n_points = length(pts),
        n_places = n_places,
        n_transitions = nparts(pn, :T),
        cospan = cospan,
    )
end

function _check_boolecube_petri_commutation_impl(x; kwargs...)
    throw(
        ArgumentError(
            "check_boolecube_petri_commutation expects a LogicalEcologicalNetworks.BooleanNetwork, " *
                "got $(typeof(x))"
        )
    )
end

# ----------------------------------------------------------------------------
# 3. check_sign_functor_naturality (influence_signs vs Jacobian sign polarity)
# ----------------------------------------------------------------------------

function _self_decay_rates(real::LEN.AbstractRealization, nv::Int)::Vector{Float64}
    if hasproperty(real, :tau)
        tau = getproperty(real, :tau)
        return Float64[inv(Float64(tau[i])) for i in 1:nv]
    elseif hasproperty(real, :gamma)
        gamma = getproperty(real, :gamma)
        return Float64[Float64(gamma[i]) for i in 1:nv]
    elseif hasproperty(real, :decay)
        decay = getproperty(real, :decay)
        return Float64[Float64(decay[i]) for i in 1:nv]
    else
        return zeros(Float64, nv)
    end
end

function _check_sign_functor_naturality_impl(
        bn::LEN.BooleanNetwork,
        real::LEN.AbstractRealization;
        inputs = nothing,
        test_points = nothing,
        atol::Real = 1.0e-12
    )
    nv = length(bn.variables)
    LEN.variable_names(real) == bn.variables || throw(
        ArgumentError(
            "realization variables $(LEN.variable_names(real)) do not match " *
                "BooleanNetwork variables $(bn.variables)"
        )
    )
    tol = Float64(atol)
    signs = LEN.influence_signs(bn)  # [src, dst] orientation
    self_decay = _self_decay_rates(real, nv)

    pts = if test_points === nothing
        Vector{Float64}[
            fill(0.5, nv),
            Float64[Float64(i) / Float64(nv + 1) for i in 1:nv],
            Float64[Float64(nv + 1 - i) / Float64(nv + 1) for i in 1:nv],
            Float64[0.2 + 0.6 * Float64((3 * i) % 5) / 4.0 for i in 1:nv],
            Float64[0.15 + 0.7 * Float64((2 * i + 1) % 4) / 3.0 for i in 1:nv],
        ]
    else
        Vector{Float64}[Float64[Float64(v) for v in p] for p in test_points]
    end
    isempty(pts) && throw(ArgumentError("test_points must be non-empty"))

    jacs = Matrix{Float64}[LEN.jacobian(real, p; inputs = inputs) for p in pts]
    edge_checks = NamedTuple[]
    n_unate = 0
    n_indet = 0
    n_failed = 0
    max_defect = 0.0

    for src in 1:nv, dst in 1:nv
        sgn = signs[src, dst]
        sgn === :none && continue
        raw_vals = Float64[J[dst, src] for J in jacs]
        eff_vals = src == dst ?
            Float64[J[dst, src] + self_decay[dst] for J in jacs] :
            raw_vals
        mn = minimum(eff_vals)
        mx = maximum(eff_vals)
        rmn = minimum(raw_vals)
        rmx = maximum(raw_vals)
        if sgn === :positive
            n_unate += 1
            defect = max(0.0, -mn)
            pass = mn >= -tol
            pass || (n_failed += 1)
            defect > max_defect && (max_defect = defect)
            push!(
                edge_checks,
                (
                    source = bn.variables[src],
                    target = bn.variables[dst],
                    expected_sign = sgn,
                    min_deriv = mn,
                    max_deriv = mx,
                    raw_jacobian_min = rmn,
                    raw_jacobian_max = rmx,
                    defect = defect,
                    pass = pass,
                )
            )
        elseif sgn === :negative
            n_unate += 1
            defect = max(0.0, mx)
            pass = mx <= tol
            pass || (n_failed += 1)
            defect > max_defect && (max_defect = defect)
            push!(
                edge_checks,
                (
                    source = bn.variables[src],
                    target = bn.variables[dst],
                    expected_sign = sgn,
                    min_deriv = mn,
                    max_deriv = mx,
                    raw_jacobian_min = rmn,
                    raw_jacobian_max = rmx,
                    defect = defect,
                    pass = pass,
                )
            )
        else
            n_indet += 1
            push!(
                edge_checks,
                (
                    source = bn.variables[src],
                    target = bn.variables[dst],
                    expected_sign = sgn,
                    min_deriv = mn,
                    max_deriv = mx,
                    raw_jacobian_min = rmn,
                    raw_jacobian_max = rmx,
                    defect = 0.0,
                    pass = true,
                )
            )
        end
    end

    return (
        all_pass = (n_failed == 0),
        max_defect = max_defect,
        n_unate_edges = n_unate,
        n_indeterminate_edges = n_indet,
        n_failed_edges = n_failed,
        edge_checks = edge_checks,
    )
end

function _check_sign_functor_naturality_impl(bn, real; kwargs...)
    throw(
        ArgumentError(
            "check_sign_functor_naturality expects (BooleanNetwork, AbstractRealization), " *
                "got ($(typeof(bn)), $(typeof(real)))"
        )
    )
end

# ----------------------------------------------------------------------------
# 4. to_stockflow_net (LotkaVolterraRealization -> OpenStockFlowCospan)
# ----------------------------------------------------------------------------

function _handles_stock_flow(x)::Bool
    return x isa LEN.LotkaVolterraRealization
end

function _to_stockflow_net_impl(
        lv::LEN.LotkaVolterraRealization;
        name::Symbol = :glv_stockflow,
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[]
    )::OpenStockFlowCospan
    species = copy(lv.network.variables)
    n = length(species)
    env_stock = (:environment in species) ? :glv_environment : :environment
    stocks = vcat(Symbol[env_stock], species)
    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]

    # 1. Explicit external immigration inflows (absent under absorbing zero boundary)
    has_immigration = false
    for i in 1:n
        imm = lv.immigration[i]
        if imm > 0.0
            has_immigration = true
            push!(flows, (Symbol(:immigration_, species[i]), env_stock, species[i], imm))
        end
    end

    # 2. Intrinsic per-capita growth / mortality flows
    for i in 1:n
        ri = lv.r[i]
        if ri > 0.0
            push!(flows, (Symbol(:growth_, species[i]), env_stock, species[i], ri))
        elseif ri < 0.0
            push!(flows, (Symbol(:mortality_, species[i]), species[i], env_stock, -ri))
        end
    end

    # 3. Intra-specific density dependence (diagonal of community matrix A)
    for i in 1:n
        aii = lv.A[i, i]
        if aii < 0.0
            push!(flows, (Symbol(:self_damping_, species[i]), species[i], env_stock, -aii))
        elseif aii > 0.0
            push!(flows, (Symbol(:self_facilitation_, species[i]), env_stock, species[i], aii))
        end
    end

    # 4. Inter-specific interactions (A[i, j] = effect of species j on species i)
    for i in 1:(n - 1), j in (i + 1):n
        aij = lv.A[i, j]
        aji = lv.A[j, i]
        if aij > 0.0 && aji < 0.0
            # Trophic transfer from prey j to predator i
            transfer = min(aij, -aji)
            push!(
                flows,
                (Symbol(:consumption_, species[j], :_to_, species[i]), species[j], species[i], transfer)
            )
            if -aji > transfer
                push!(
                    flows,
                    (
                        Symbol(:predation_loss_, species[j], :_by_, species[i]),
                        species[j], env_stock, -aji - transfer,
                    )
                )
            elseif aij > transfer
                push!(
                    flows,
                    (
                        Symbol(:assimilation_gain_, species[i], :_from_, species[j]),
                        env_stock, species[i], aij - transfer,
                    )
                )
            end
        elseif aji > 0.0 && aij < 0.0
            # Trophic transfer from prey i to predator j
            transfer = min(aji, -aij)
            push!(
                flows,
                (Symbol(:consumption_, species[i], :_to_, species[j]), species[i], species[j], transfer)
            )
            if -aij > transfer
                push!(
                    flows,
                    (
                        Symbol(:predation_loss_, species[i], :_by_, species[j]),
                        species[i], env_stock, -aij - transfer,
                    )
                )
            elseif aji > transfer
                push!(
                    flows,
                    (
                        Symbol(:assimilation_gain_, species[j], :_from_, species[i]),
                        env_stock, species[j], aji - transfer,
                    )
                )
            end
        else
            if aij > 0.0
                push!(
                    flows,
                    (Symbol(:facilitation_, species[j], :_on_, species[i]), env_stock, species[i], aij)
                )
            elseif aij < 0.0
                push!(
                    flows,
                    (Symbol(:inhibition_, species[j], :_on_, species[i]), species[i], env_stock, -aij)
                )
            end
            if aji > 0.0
                push!(
                    flows,
                    (Symbol(:facilitation_, species[i], :_on_, species[j]), env_stock, species[j], aji)
                )
            elseif aji < 0.0
                push!(
                    flows,
                    (Symbol(:inhibition_, species[i], :_on_, species[j]), species[j], env_stock, -aji)
                )
            end
        end
    end

    l_ports = isempty(left) ? (has_immigration ? Symbol[env_stock] : Symbol[]) :
        collect(Symbol, left)
    r_ports = isempty(right) ? species : collect(Symbol, right)
    return open_stock_flow_cospan(name, stocks, flows; left = l_ports, right = r_ports, raw = lv)
end

function _to_stockflow_net_impl(x; kwargs...)
    throw(
        ArgumentError(
            "to_stockflow_net expects a LogicalEcologicalNetworks.LotkaVolterraRealization, " *
                "got $(typeof(x))"
        )
    )
end

function _open_stock_flow_cospan_impl(lv::LEN.LotkaVolterraRealization; kwargs...)
    return _to_stockflow_net_impl(lv; kwargs...)
end

# ----------------------------------------------------------------------------
# 5. Direct boolean-petri-correspondence/1 certificate export from BooleanNetwork
# ----------------------------------------------------------------------------

function CategoricalEcology.export_boolean_petri_certificate(
        dest,
        bn::LEN.BooleanNetwork,
        test_state::AbstractVector{<:Real};
        tau::AbstractVector{<:Real} = ones(Rational{BigInt}, length(bn.variables)),
        inputs = nothing
    )
    nv = length(bn.variables)
    nrows = 1 << nv
    tables = [Vector{Bool}(undef, nrows) for _ in 1:nv]
    b_vec = Vector{Bool}(undef, nv)
    for mask in 0:(nrows - 1)
        for j in 1:nv
            b_vec[j] = ((mask >> (j - 1)) & 1) == 1
        end
        nxt = LEN.evaluate_boolean(bn, b_vec; inputs = inputs)
        for i in 1:nv
            tables[i][mask + 1] = nxt[i]
        end
    end
    return CategoricalEcology.export_boolean_petri_certificate(dest, tables, tau, test_state)
end

function CategoricalEcology.export_boolean_petri_certificate(
        bn::LEN.BooleanNetwork,
        test_state::AbstractVector{<:Real};
        tau::AbstractVector{<:Real} = ones(Rational{BigInt}, length(bn.variables)),
        inputs = nothing
    )
    return CategoricalEcology.export_boolean_petri_certificate(
        nothing, bn, test_state; tau = tau, inputs = inputs
    )
end

end # module CategoricalEcologyLogicalNetworksExt
