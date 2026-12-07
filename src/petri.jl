#=
Native Catlab/ACSets open Petri nets (`SchPetriNet`, `PetriNet`, `OpenPetriCospan`) and
Baez–Pollard (2017) mass-action semantics without any external `AlgebraicPetri` dependency.

Domain-specific lifters for `LogicalEcologicalNetworks.jl` live in the zero-overwrite
weak-dependency extension `ext/CategoricalEcologyLogicalNetworksExt.jl`.
=#

# ----------------------------------------------------------------------------
# Catlab ACSet schema for labelled Petri nets (no external AlgebraicPetri dep)
# ----------------------------------------------------------------------------

"""
    SchPetriNet

Catlab `FreeSchema` presentation for labelled Petri nets (`S` places/species,
`T` transitions, `I` input arcs `it::Hom(I, T), is::Hom(I, S)`, `O` output arcs
`ot::Hom(O, T), os::Hom(O, S)`, place names `sname`, and transition names `tname`).
"""
@present SchPetriNet(FreeSchema) begin
    S::Ob
    T::Ob
    I::Ob
    O::Ob
    it::Hom(I, T)
    is::Hom(I, S)
    ot::Hom(O, T)
    os::Hom(O, S)

    Name::AttrType
    sname::Attr(S, Name)
    tname::Attr(T, Name)
end

"""
    PetriNet

Native Catlab `ACSet` representing a labelled Petri net (Baez & Pollard 2017; Gaucherel &
Pommereau 2019) with places `S`, transitions `T`, input arcs `I`, output arcs `O`, and
place/transition name attributes `sname` and `tname`.
"""
@acset_type PetriNet(SchPetriNet, index = [:it, :is, :ot, :os])

# ----------------------------------------------------------------------------
# OpenPetriCospan <: AbstractOpenEcologicalSystem
# ----------------------------------------------------------------------------

"""
    OpenPetriCospan{R <: Real} <: AbstractOpenEcologicalSystem

Catlab-backed Baez–Pollard open Petri net cospan over a native [`PetriNet`](@ref):
- `name`: identifier
- `net`: Catlab [`PetriNet`](@ref)`{Symbol}` apex
- `place_names`: ordered place/species names (`S`)
- `transition_names`: ordered transition names (`T`)
- `rates`: non-negative transition kinetic rates (`Vector{R}`, preserving exact
  `Rational`/`Int` arithmetic when provided)
- `left_ports`, `right_ports`: ordered domain and codomain boundary place names
- `raw`: optional originating ecological model (e.g. `LogicalEcologicalNetworks.BooleanNetwork`)

Supports `compose` (also via qualified `Catlab.Theories.⋅`), `otimes` (`⊗`), `oapply`,
`dom`, `codom`, `apex`, `legs`, `feet`, `ports`, [`stoichiometry_matrix`](@ref),
[`check_pinvariant`](@ref), and [`mass_action_ode`](@ref).
"""
struct OpenPetriCospan{R <: Real} <: AbstractOpenEcologicalSystem
    name::Symbol
    net::PetriNet{Symbol}
    place_names::Vector{Symbol}
    transition_names::Vector{Symbol}
    rates::Vector{R}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    raw::Any
end

function _uf_find!(parent::Vector{Int}, x::Int)::Int
    while parent[x] != x
        parent[x] = parent[parent[x]]
        x = parent[x]
    end
    return x
end

function _resolve_petri_ports(
        place_names::Vector{Symbol},
        port_spec::AbstractVector{Symbol},
        side::Symbol
    )::Vector{Symbol}
    known = Set{Symbol}(place_names)
    out = Vector{Symbol}(undef, length(port_spec))
    for (k, p) in enumerate(port_spec)
        p in known || throw(
            CospanInterfaceError(
                :open_petri_cospan,
                "$side port :$p not in PetriNet place names"
            )
        )
        out[k] = p
    end
    return out
end

function _resolve_petri_ports(
        place_names::Vector{Symbol},
        port_spec::AbstractVector{<:Integer},
        side::Symbol
    )::Vector{Symbol}
    ns = length(place_names)
    out = Vector{Symbol}(undef, length(port_spec))
    for (k, idx) in enumerate(port_spec)
        i = Int(idx)
        (1 <= i <= ns) || throw(
            CospanInterfaceError(
                :open_petri_cospan,
                "$side port index $i out of range 1:$ns"
            )
        )
        out[k] = place_names[i]
    end
    return out
end

function _resolve_petri_rates(nt::Int, ::Nothing)::Vector{Float64}
    return ones(Float64, nt)
end

function _resolve_petri_rates(nt::Int, rates::AbstractVector{R})::Vector{R} where {R <: Real}
    length(rates) == nt || throw(
        ArgumentError("rates length ($(length(rates))) must equal number of transitions ($nt)")
    )
    out = Vector{R}(undef, nt)
    for t in 1:nt
        r = rates[t]
        if r isa AbstractFloat
            (isfinite(r) && r >= zero(R)) || throw(
                ArgumentError("rates[$t] must be finite and non-negative, got $r")
            )
        else
            r >= zero(R) || throw(
                ArgumentError("rates[$t] must be non-negative, got $r")
            )
        end
        out[t] = r
    end
    return out
end

function _copy_petri_symbol_net(net::PetriNet)::Tuple{PetriNet{Symbol}, Vector{Symbol}, Vector{Symbol}}
    ns = nparts(net, :S)
    nt = nparts(net, :T)
    pnames = Vector{Symbol}(undef, ns)
    for s in 1:ns
        pnames[s] = Symbol(subpart(net, s, :sname))
    end
    allunique(pnames) || throw(
        ArgumentError("PetriNet place names must be unique, got $pnames")
    )
    tnames = Vector{Symbol}(undef, nt)
    for t in 1:nt
        tnames[t] = Symbol(subpart(net, t, :tname))
    end
    pn = PetriNet{Symbol}()
    for nm in pnames
        add_part!(pn, :S; sname = nm)
    end
    for nm in tnames
        add_part!(pn, :T; tname = nm)
    end
    for arc in parts(net, :I)
        add_part!(pn, :I; it = subpart(net, arc, :it), is = subpart(net, arc, :is))
    end
    for arc in parts(net, :O)
        add_part!(pn, :O; ot = subpart(net, arc, :ot), os = subpart(net, arc, :os))
    end
    return pn, pnames, tnames
end

"""
    open_petri_cospan(net::PetriNet, dom_places, codom_places;
                      rates = nothing, name = :petri, raw = nothing) -> OpenPetriCospan
    open_petri_cospan(net::PetriNet; left = Symbol[], right = Symbol[],
                      rates = nothing, name = :petri, raw = nothing) -> OpenPetriCospan

Construct an [`OpenPetriCospan`](@ref) from a native Catlab [`PetriNet`](@ref) and boundary
place specifications `dom_places` and `codom_places` (vectors of place `Symbol` names or
1-based integer place indices).

When `rates === nothing`, every transition receives unit rate `1.0`. Passing an exact
`Vector{<:Integer}` or `Vector{<:Rational}` preserves exact rational arithmetic through
composition and [`mass_action_ode`](@ref).
"""
function open_petri_cospan(
        net::PetriNet,
        dom_places::AbstractVector,
        codom_places::AbstractVector;
        rates = nothing,
        name::Symbol = :petri,
        raw = nothing
    )
    pn, pnames, tnames = _copy_petri_symbol_net(net)
    left_ports = _resolve_petri_ports(pnames, dom_places, :dom)
    right_ports = _resolve_petri_ports(pnames, codom_places, :codom)
    rvec = _resolve_petri_rates(length(tnames), rates)
    return OpenPetriCospan(name, pn, pnames, tnames, rvec, left_ports, right_ports, raw)
end

function open_petri_cospan(
        net::PetriNet;
        left::AbstractVector = Symbol[],
        right::AbstractVector = Symbol[],
        rates = nothing,
        name::Symbol = :petri,
        raw = nothing
    )
    return open_petri_cospan(net, left, right; rates = rates, name = name, raw = raw)
end

dom(c::OpenPetriCospan) = EcologyInterface(c.left_ports)
codom(c::OpenPetriCospan) = EcologyInterface(c.right_ports)
apex(c::OpenPetriCospan) = c.net
feet(c::OpenPetriCospan) = (dom(c), codom(c))
ports(c::OpenPetriCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function legs(c::OpenPetriCospan)
    idx = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(c.place_names))
    return (
        left = Int[idx[p] for p in c.left_ports],
        right = Int[idx[p] for p in c.right_ports],
    )
end

function _disambiguate_name(base::Symbol, taken::Set{Symbol})::Symbol
    cand = base
    k = 2
    while cand in taken
        cand = Symbol(base, :_, k)
        k += 1
    end
    push!(taken, cand)
    return cand
end

function compose(a::OpenPetriCospan{R1}, b::OpenPetriCospan{R2}) where {R1 <: Real, R2 <: Real}
    length(a.right_ports) == length(b.left_ports) || throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    idx_a = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(a.place_names))
    idx_b = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(b.place_names))
    pairs = Tuple{Int, Int}[
        (idx_a[a.right_ports[k]], idx_b[b.left_ports[k]])
            for k in eachindex(a.right_ports)
    ]
    new_places, map_a, map_b = _quotient_partition(
        a.place_names, b.place_names, pairs, Set{Symbol}()
    )
    pn = PetriNet{Symbol}()
    for nm in new_places
        add_part!(pn, :S; sname = nm)
    end
    taken_t = Set{Symbol}()
    new_tnames = Symbol[]
    nt_a = nparts(a.net, :T)
    nt_b = nparts(b.net, :T)
    for t in 1:nt_a
        tn = _disambiguate_name(a.transition_names[t], taken_t)
        push!(new_tnames, tn)
        add_part!(pn, :T; tname = tn)
    end
    for t in 1:nt_b
        tn = _disambiguate_name(b.transition_names[t], taken_t)
        push!(new_tnames, tn)
        add_part!(pn, :T; tname = tn)
    end
    for arc in parts(a.net, :I)
        add_part!(pn, :I; it = subpart(a.net, arc, :it), is = map_a[subpart(a.net, arc, :is)])
    end
    for arc in parts(a.net, :O)
        add_part!(pn, :O; ot = subpart(a.net, arc, :ot), os = map_a[subpart(a.net, arc, :os)])
    end
    for arc in parts(b.net, :I)
        add_part!(
            pn, :I;
            it = nt_a + subpart(b.net, arc, :it),
            is = map_b[subpart(b.net, arc, :is)]
        )
    end
    for arc in parts(b.net, :O)
        add_part!(
            pn, :O;
            ot = nt_a + subpart(b.net, arc, :ot),
            os = map_b[subpart(b.net, arc, :os)]
        )
    end
    R = promote_type(R1, R2)
    new_rates = Vector{R}(undef, nt_a + nt_b)
    for t in 1:nt_a
        new_rates[t] = convert(R, a.rates[t])
    end
    for t in 1:nt_b
        new_rates[nt_a + t] = convert(R, b.rates[t])
    end
    left_new = Symbol[new_places[map_a[idx_a[p]]] for p in a.left_ports]
    right_new = Symbol[new_places[map_b[idx_b[p]]] for p in b.right_ports]
    return OpenPetriCospan{R}(
        Symbol(a.name, :_, b.name), pn, new_places, new_tnames, new_rates,
        left_new, right_new, nothing
    )
end

function otimes(a::OpenPetriCospan{R1}, b::OpenPetriCospan{R2}) where {R1 <: Real, R2 <: Real}
    na = length(a.place_names)
    nb = length(b.place_names)
    taken_s = Set{Symbol}(a.place_names)
    b_pnames = Vector{Symbol}(undef, nb)
    b_pmap = Dict{Symbol, Symbol}()
    for (j, nm) in enumerate(b.place_names)
        cand = _disambiguate_name(nm, taken_s)
        b_pnames[j] = cand
        b_pmap[nm] = cand
    end
    new_places = vcat(a.place_names, b_pnames)
    pn = PetriNet{Symbol}()
    for nm in new_places
        add_part!(pn, :S; sname = nm)
    end
    taken_t = Set{Symbol}()
    new_tnames = Symbol[]
    nt_a = nparts(a.net, :T)
    nt_b = nparts(b.net, :T)
    for t in 1:nt_a
        tn = _disambiguate_name(a.transition_names[t], taken_t)
        push!(new_tnames, tn)
        add_part!(pn, :T; tname = tn)
    end
    for t in 1:nt_b
        tn = _disambiguate_name(b.transition_names[t], taken_t)
        push!(new_tnames, tn)
        add_part!(pn, :T; tname = tn)
    end
    for arc in parts(a.net, :I)
        add_part!(pn, :I; it = subpart(a.net, arc, :it), is = subpart(a.net, arc, :is))
    end
    for arc in parts(a.net, :O)
        add_part!(pn, :O; ot = subpart(a.net, arc, :ot), os = subpart(a.net, arc, :os))
    end
    for arc in parts(b.net, :I)
        add_part!(pn, :I; it = nt_a + subpart(b.net, arc, :it), is = na + subpart(b.net, arc, :is))
    end
    for arc in parts(b.net, :O)
        add_part!(pn, :O; ot = nt_a + subpart(b.net, arc, :ot), os = na + subpart(b.net, arc, :os))
    end
    R = promote_type(R1, R2)
    new_rates = Vector{R}(undef, nt_a + nt_b)
    for t in 1:nt_a
        new_rates[t] = convert(R, a.rates[t])
    end
    for t in 1:nt_b
        new_rates[nt_a + t] = convert(R, b.rates[t])
    end
    left_new = vcat(a.left_ports, Symbol[b_pmap[p] for p in b.left_ports])
    right_new = vcat(a.right_ports, Symbol[b_pmap[p] for p in b.right_ports])
    return OpenPetriCospan{R}(
        Symbol(a.name, :_x_, b.name), pn, new_places, new_tnames, new_rates,
        left_new, right_new, nothing
    )
end

function _oapply_petri_typed(
        uwd::UndirectedWiringDiagram,
        b_ids::Vector{Int},
        box_cospans::Vector{<:OpenPetriCospan},
        ::Type{R}
    )::OpenPetriCospan{R} where {R <: Real}
    offsets = Int[]
    total_places = 0
    for c in box_cospans
        push!(offsets, total_places)
        total_places += length(c.place_names)
    end
    parent = collect(1:total_places)
    junction_rep = Dict{Int, Int}()
    for (bi, b) in enumerate(b_ids)
        c = box_cospans[bi]
        p_all = vcat(c.left_ports, c.right_ports)
        idx_c = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(c.place_names))
        b_ports = collect(ports(uwd, b))
        length(b_ports) == length(p_all) || throw(
            CospanInterfaceError(
                :oapply,
                "box :$(subpart(uwd, b, :name)) has $(length(b_ports)) UWD ports, " *
                    "expected $(length(p_all)) boundary ports"
            )
        )
        for (k, pid) in enumerate(b_ports)
            j = junction(uwd, pid)
            place_global = offsets[bi] + idx_c[p_all[k]]
            if haskey(junction_rep, j)
                r1 = _uf_find!(parent, junction_rep[j])
                r2 = _uf_find!(parent, place_global)
                r1 != r2 && (parent[r2] = r1)
            else
                junction_rep[j] = place_global
            end
        end
    end

    root_to_new = Dict{Int, Int}()
    new_places = Symbol[]
    taken_s = Set{Symbol}()
    for (bi, c) in enumerate(box_cospans)
        for (i, nm) in enumerate(c.place_names)
            r = _uf_find!(parent, offsets[bi] + i)
            if !haskey(root_to_new, r)
                cand = _disambiguate_name(nm, taken_s)
                push!(new_places, cand)
                root_to_new[r] = length(new_places)
            end
        end
    end

    pn = PetriNet{Symbol}()
    for nm in new_places
        add_part!(pn, :S; sname = nm)
    end
    taken_t = Set{Symbol}()
    new_tnames = Symbol[]
    new_rates = R[]
    t_offset = 0
    for (bi, c) in enumerate(box_cospans)
        nt_c = nparts(c.net, :T)
        for t in 1:nt_c
            tn = _disambiguate_name(c.transition_names[t], taken_t)
            push!(new_tnames, tn)
            add_part!(pn, :T; tname = tn)
            push!(new_rates, convert(R, c.rates[t]))
        end
        for arc in parts(c.net, :I)
            s_new = root_to_new[_uf_find!(parent, offsets[bi] + subpart(c.net, arc, :is))]
            add_part!(pn, :I; it = t_offset + subpart(c.net, arc, :it), is = s_new)
        end
        for arc in parts(c.net, :O)
            s_new = root_to_new[_uf_find!(parent, offsets[bi] + subpart(c.net, arc, :os))]
            add_part!(pn, :O; ot = t_offset + subpart(c.net, arc, :ot), os = s_new)
        end
        t_offset += nt_c
    end

    outer_ports = Symbol[]
    for op in ports(uwd; outer = true)
        j = junction(uwd, op; outer = true)
        haskey(junction_rep, j) &&
            push!(outer_ports, new_places[root_to_new[_uf_find!(parent, junction_rep[j])]])
    end
    return OpenPetriCospan{R}(
        :uwd_petri_composite, pn, new_places, new_tnames, new_rates,
        outer_ports, Symbol[], nothing
    )
end

"""
    oapply(uwd::UndirectedWiringDiagram,
           cospans::AbstractDict{Symbol, <:OpenPetriCospan}) -> OpenPetriCospan

Compose open Petri nets along a Catlab `UndirectedWiringDiagram` (`@relation`), gluing all
boundary places wired to the same junction and exposing the diagram's outer ports.
"""
function oapply(
        uwd::UndirectedWiringDiagram,
        cospans::AbstractDict{Symbol, OpenPetriCospan{R}}
    )::OpenPetriCospan{R} where {R <: Real}
    b_ids = Int[b for b in boxes(uwd)]
    isempty(b_ids) &&
        throw(CospanInterfaceError(:oapply, "UndirectedWiringDiagram has no boxes"))
    box_cospans = OpenPetriCospan{R}[]
    for b in b_ids
        bname = subpart(uwd, b, :name)
        haskey(cospans, bname) || throw(
            CospanInterfaceError(:oapply, "missing OpenPetriCospan for box :$bname")
        )
        push!(box_cospans, cospans[bname])
    end
    return _oapply_petri_typed(uwd, b_ids, box_cospans, R)
end

function oapply(
        uwd::UndirectedWiringDiagram,
        cospans::AbstractDict{Symbol, <:OpenPetriCospan}
    )
    b_ids = Int[b for b in boxes(uwd)]
    isempty(b_ids) &&
        throw(CospanInterfaceError(:oapply, "UndirectedWiringDiagram has no boxes"))
    box_cospans = OpenPetriCospan[]
    for b in b_ids
        bname = subpart(uwd, b, :name)
        haskey(cospans, bname) || throw(
            CospanInterfaceError(:oapply, "missing OpenPetriCospan for box :$bname")
        )
        push!(box_cospans, cospans[bname])
    end
    R = eltype(box_cospans[1].rates)
    for k in 2:length(box_cospans)
        R = promote_type(R, eltype(box_cospans[k].rates))
    end
    return _oapply_petri_typed(uwd, b_ids, box_cospans, R)
end

# ----------------------------------------------------------------------------
# Stoichiometry, P-invariants & exact Baez–Pollard mass-action ODE functor
# ----------------------------------------------------------------------------

function _petri_io_matrices(pn::PetriNet)::Tuple{Matrix{Int}, Matrix{Int}}
    ns = nparts(pn, :S)
    nt = nparts(pn, :T)
    I_mat = zeros(Int, ns, nt)
    O_mat = zeros(Int, ns, nt)
    for arc in parts(pn, :I)
        I_mat[subpart(pn, arc, :is), subpart(pn, arc, :it)] += 1
    end
    for arc in parts(pn, :O)
        O_mat[subpart(pn, arc, :os), subpart(pn, arc, :ot)] += 1
    end
    return I_mat, O_mat
end

"""
    stoichiometry_matrix(pn::PetriNet) -> Matrix{Int}
    stoichiometry_matrix(c::OpenPetriCospan) -> Matrix{Int}

Compute the integer net stoichiometry matrix ``S = O - I`` of size
`(n_places, n_transitions)` for a [`PetriNet`](@ref) or [`OpenPetriCospan`](@ref).
"""
function stoichiometry_matrix(pn::PetriNet)::Matrix{Int}
    I_mat, O_mat = _petri_io_matrices(pn)
    return O_mat - I_mat
end

stoichiometry_matrix(c::OpenPetriCospan)::Matrix{Int} = stoichiometry_matrix(c.net)

"""
    check_pinvariant(pn::PetriNet, weights::AbstractVector{<:Real}; atol = 0) -> NamedTuple
    check_pinvariant(c::OpenPetriCospan, weights::AbstractVector{<:Real}; atol = 0) -> NamedTuple

Verify whether `weights` is a place invariant (P-invariant) satisfying ``w^{\\top} S = 0``
across every transition of `pn`, where ``S = O - I`` is [`stoichiometry_matrix`](@ref)`(pn)`.

Preserves exact `Int` / `Rational` arithmetic when `weights` is exact. Returns
`(all_pass, max_defect, residual)`.
"""
function check_pinvariant(
        pn::PetriNet,
        weights::AbstractVector{W};
        atol::Real = 0
    ) where {W <: Real}
    ns = nparts(pn, :S)
    length(weights) == ns || throw(
        ArgumentError("weights length ($(length(weights))) must equal number of places ($ns)")
    )
    S = stoichiometry_matrix(pn)
    nt = size(S, 2)
    res = Vector{W}(undef, nt)
    @inbounds for t in 1:nt
        acc = zero(W)
        for s in 1:ns
            acc += weights[s] * S[s, t]
        end
        res[t] = acc
    end
    max_def = isempty(res) ? zero(W) : maximum(abs, res)
    return (
        all_pass = Bool(max_def <= atol),
        max_defect = max_def,
        residual = res,
    )
end

function check_pinvariant(
        c::OpenPetriCospan,
        weights::AbstractVector{<:Real};
        atol::Real = 0
    )
    return check_pinvariant(c.net, weights; atol = atol)
end

"""
    mass_action_ode(pn::PetriNet, rates::AbstractVector{<:Real}) -> Function
    mass_action_ode(c::OpenPetriCospan) -> Function

Return the exact Baez–Pollard (2017) mass-action ODE vector field:

```math
\\dot x_s = \\sum_{t \\in T} r_t (O_{s, t} - I_{s, t}) \\prod_{s' \\in S} x_{s'}^{I_{s', t}}.
```

Preserves exact `Rational` / `Rational{BigInt}` arithmetic whenever both `rates` and state
vector `x` are exact.
"""
function mass_action_ode(pn::PetriNet, rates::AbstractVector{R})::Function where {R <: Real}
    ns = nparts(pn, :S)
    nt = nparts(pn, :T)
    length(rates) == nt || throw(
        ArgumentError("rates length ($(length(rates))) must equal number of transitions ($nt)")
    )
    rates_vec = _resolve_petri_rates(nt, rates)
    I_mat, O_mat = _petri_io_matrices(pn)
    inputs_per_t = Vector{Vector{Tuple{Int, Int}}}(undef, nt)
    net_per_t = Vector{Vector{Tuple{Int, Int}}}(undef, nt)
    for t in 1:nt
        in_t = Tuple{Int, Int}[]
        net_t = Tuple{Int, Int}[]
        for s in 1:ns
            m_in = I_mat[s, t]
            m_in > 0 && push!(in_t, (s, m_in))
            delta = O_mat[s, t] - m_in
            delta != 0 && push!(net_t, (s, delta))
        end
        inputs_per_t[t] = in_t
        net_per_t[t] = net_t
    end
    return let ns = ns, nt = nt, rates_vec = rates_vec,
            inputs_per_t = inputs_per_t, net_per_t = net_per_t
        function _mass_action_rhs(x::AbstractVector{X}) where {X <: Real}
            length(x) == ns || throw(
                ArgumentError(
                    "state vector length ($(length(x))) must equal number of places ($ns)"
                )
            )
            T = promote_type(R, X)
            dx = zeros(T, ns)
            @inbounds for t in 1:nt
                flux = convert(T, rates_vec[t])
                for (s, mult) in inputs_per_t[t]
                    flux *= convert(T, x[s])^mult
                end
                for (s, delta) in net_per_t[t]
                    dx[s] += delta * flux
                end
            end
            return dx
        end
    end
end

mass_action_ode(c::OpenPetriCospan)::Function = mass_action_ode(c.net, c.rates)

# ----------------------------------------------------------------------------
# Weak-dependency extension entry points for LogicalEcologicalNetworks.jl (#22)
# ----------------------------------------------------------------------------

"""
    to_petri_net(bn; encoding = :minterm, inputs = nothing, tau = ..., name = ...) -> OpenPetriCospan

Lift a `LogicalEcologicalNetworks.BooleanNetwork` into a native Catlab [`OpenPetriCospan`](@ref)
(requires `using LogicalEcologicalNetworks`).

- `encoding = :minterm` (default; Chaouiya et al. / Gaucherel–Pommereau 2019): creates
  complementary places `(var_off, var_on)` for every endogenous variable and exogenous input,
  and one activation/deactivation transition per truth-table row with catalytic read-arcs and
  rate `1 / tau[i]`. Under Baez–Pollard [`mass_action_ode`](@ref), this satisfies the exact
  commuting functor square ``\\mathbf{MassAction} \\circ F_{\\mathrm{Petri}}^{\\mathrm{minterm}} = \\mathbf{BooleCube}``.
- `encoding = :clause`: encodes disjunctive reaction clauses directly as transitions for
  contrast and syntax-dependence defect auditing.
"""
function to_petri_net(bn; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyLogicalNetworksExt,
        :to_petri_net, :LogicalEcologicalNetworks
    )
    return ext._to_petri_net_impl(bn; kwargs...)
end

"""
    check_boolecube_petri_commutation(bn; encoding = :minterm, tau = ..., inputs = nothing,
                                      test_points = nothing, atol = 1e-12) -> NamedTuple

Verify the exact commuting functor square
``\\mathbf{MassAction} \\circ F_{\\mathrm{Petri}}^{\\mathrm{minterm}} = \\mathbf{BooleCube}``
between [`to_petri_net`](@ref) + [`mass_action_ode`](@ref) on complementary markings
`(1 - x_i, x_i)` and `LogicalEcologicalNetworks.boole_cube` across interior rational points
and Boolean vertices (requires `using LogicalEcologicalNetworks`).

Returns `(all_pass, max_defect, pinvariant_pass, vertex_correspondence_pass, encoding,
n_points, n_places, n_transitions, cospan)`.
"""
function check_boolecube_petri_commutation(bn; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyLogicalNetworksExt,
        :check_boolecube_petri_commutation, :LogicalEcologicalNetworks
    )
    return ext._check_boolecube_petri_commutation_impl(bn; kwargs...)
end

"""
    check_sign_functor_naturality(bn, real; inputs = nothing, test_points = nothing,
                                  atol = 1e-12) -> NamedTuple

Verify sign-functor compatibility between `LogicalEcologicalNetworks.influence_signs(bn)` and
the Jacobian `LogicalEcologicalNetworks.jacobian(real, x; inputs)` of a continuous ODE
realization `real` on `(0, 1)^N`, checking that every unate (`:positive` or `:negative`)
regulatory edge respects its Boolean polarity (requires `using LogicalEcologicalNetworks`).

Returns `(all_pass, max_defect, n_unate_edges, n_indeterminate_edges, n_failed_edges,
edge_checks)`.
"""
function check_sign_functor_naturality(bn, real; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyLogicalNetworksExt,
        :check_sign_functor_naturality, :LogicalEcologicalNetworks
    )
    return ext._check_sign_functor_naturality_impl(bn, real; kwargs...)
end

"""
    to_stockflow_net(lv; name = :glv_stockflow, left = Symbol[], right = Symbol[]) -> OpenStockFlowCospan

Lift a literal-abundance `LogicalEcologicalNetworks.LotkaVolterraRealization` (absorbing zero
boundary or open immigration) into a mass-conserving [`OpenStockFlowCospan`](@ref) backed by
[`StockFlowNet`](@ref) (requires `using LogicalEcologicalNetworks`).
"""
function to_stockflow_net(lv; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyLogicalNetworksExt,
        :to_stockflow_net, :LogicalEcologicalNetworks
    )
    return ext._to_stockflow_net_impl(lv; kwargs...)
end
