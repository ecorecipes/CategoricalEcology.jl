#=
Priority 2 categorical semantics extensions:
1. `oapply` / `oapply_stockflow` on `OpenStockFlowCospan` over Catlab `UndirectedWiringDiagram`s;
2. Executable ODE semantics (`StockFlowODE`, `stockflow_ode_rhs`) and spatial-Laplacian
   coupling functor (`spatial_laplacian_cospan`, `SpatialStockFlowSystem`, `couple_spatial_stockflow`);
3. Trait-stratified stock-flow ports (`stratify_stockflow`) preserving strain/phenotype identity
   across dispersal ports while sharing resource ports;
4. Coupled ecological + quantitative-genetic cospans (`OpenEcoEvoCospan`, `open_eco_evo_cospan`,
   `eco_evo_ode_rhs`) and co-evolutionary asymmetry diagnostics (`coevolutionary_asymmetry_index`).
=#

# ----------------------------------------------------------------------------
# 1. UndirectedWiringDiagram `oapply` for OpenStockFlowCospan
# ----------------------------------------------------------------------------

function _oapply_stockflow_impl(
        uwd::UndirectedWiringDiagram,
        b_ids::Vector{Int},
        box_cospans::Vector{OpenStockFlowCospan},
        name::Symbol,
    )::OpenStockFlowCospan
    offsets = Int[]
    total_stocks = 0
    for c in box_cospans
        push!(offsets, total_stocks)
        total_stocks += length(c.stock_names)
    end
    parent = collect(1:total_stocks)
    junction_rep = Dict{Int, Int}()
    for (bi, b) in enumerate(b_ids)
        c = box_cospans[bi]
        p_all = vcat(c.left_ports, c.right_ports)
        idx_c = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(c.stock_names))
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
            stock_global = offsets[bi] + idx_c[p_all[k]]
            if haskey(junction_rep, j)
                r1 = _uf_find!(parent, junction_rep[j])
                r2 = _uf_find!(parent, stock_global)
                r1 != r2 && (parent[r2] = r1)
            else
                junction_rep[j] = stock_global
            end
        end
    end

    root_to_new = Dict{Int, Int}()
    new_stocks = Symbol[]
    taken_s = Set{Symbol}()
    for (bi, c) in enumerate(box_cospans)
        for (i, nm) in enumerate(c.stock_names)
            r = _uf_find!(parent, offsets[bi] + i)
            if !haskey(root_to_new, r)
                cand = _disambiguate_name(nm, taken_s)
                push!(new_stocks, cand)
                root_to_new[r] = length(new_stocks)
            end
        end
    end

    taken_f = Set{Symbol}()
    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]
    for (bi, c) in enumerate(box_cospans)
        for f in parts(c.net, :Flow)
            u_new = new_stocks[root_to_new[_uf_find!(parent, offsets[bi] + subpart(c.net, f, :fsrc))]]
            v_new = new_stocks[root_to_new[_uf_find!(parent, offsets[bi] + subpart(c.net, f, :ftgt))]]
            raw_fnm = subpart(c.net, f, :fname)::Symbol
            fnm = _disambiguate_name(raw_fnm, taken_f)
            rate = subpart(c.net, f, :rate)::Float64
            push!(flows, (fnm, u_new, v_new, rate))
        end
    end

    outer_ports = Symbol[]
    for op in ports(uwd; outer = true)
        j = junction(uwd, op; outer = true)
        if haskey(junction_rep, j)
            push!(outer_ports, new_stocks[root_to_new[_uf_find!(parent, junction_rep[j])]])
        end
    end
    return open_stock_flow_cospan(
        name, new_stocks, flows;
        left = outer_ports, right = Symbol[]
    )
end

"""
    oapply(uwd::UndirectedWiringDiagram,
           cospans::AbstractDict{Symbol, <:OpenStockFlowCospan}) -> OpenStockFlowCospan

Compose open stock-and-flow networks along a Catlab `UndirectedWiringDiagram` (`@relation`),
gluing all boundary stocks wired to the same junction and exposing the diagram's outer ports.
Preserves exact stoichiometric mass conservation (`is_mass_conserving`).
"""
function oapply(
        uwd::UndirectedWiringDiagram,
        cospans::AbstractDict{Symbol, <:OpenStockFlowCospan}
    )::OpenStockFlowCospan
    b_ids = Int[b for b in boxes(uwd)]
    isempty(b_ids) &&
        throw(CospanInterfaceError(:oapply, "UndirectedWiringDiagram has no boxes"))
    box_cospans = OpenStockFlowCospan[]
    for b in b_ids
        bname = subpart(uwd, b, :name)
        haskey(cospans, bname) || throw(
            CospanInterfaceError(:oapply, "missing OpenStockFlowCospan for box :$bname")
        )
        push!(box_cospans, cospans[bname])
    end
    return _oapply_stockflow_impl(uwd, b_ids, box_cospans, :uwd_stockflow_composite)
end

"""
    oapply_stockflow(uwd::UndirectedWiringDiagram,
                     cospans::AbstractDict{Symbol, <:OpenStockFlowCospan};
                     name = :uwd_stockflow_composite) -> OpenStockFlowCospan

Named convenience wrapper around [`oapply`](@ref) for [`OpenStockFlowCospan`](@ref)
composition over a Catlab `UndirectedWiringDiagram`, allowing a custom composite `name`.
"""
function oapply_stockflow(
        uwd::UndirectedWiringDiagram,
        cospans::AbstractDict{Symbol, <:OpenStockFlowCospan};
        name::Symbol = :uwd_stockflow_composite
    )::OpenStockFlowCospan
    b_ids = Int[b for b in boxes(uwd)]
    isempty(b_ids) &&
        throw(CospanInterfaceError(:oapply, "UndirectedWiringDiagram has no boxes"))
    box_cospans = OpenStockFlowCospan[]
    for b in b_ids
        bname = subpart(uwd, b, :name)
        haskey(cospans, bname) || throw(
            CospanInterfaceError(:oapply, "missing OpenStockFlowCospan for box :$bname")
        )
        push!(box_cospans, cospans[bname])
    end
    return _oapply_stockflow_impl(uwd, b_ids, box_cospans, name)
end

# ----------------------------------------------------------------------------
# 2. ODE Semantics for OpenStockFlowCospan & Spatial-Laplacian Coupling Functor
# ----------------------------------------------------------------------------

"""
    StockFlowODE

Executable ODE vector field compiled from an [`OpenStockFlowCospan`](@ref) by
[`stockflow_ode_rhs`](@ref). Callable both out-of-place `rhs(u)` (or `rhs(u, p, t)`) and
in-place `rhs(du, u, p, t)` (SciML-compatible signature).

# Fields
- `name::Symbol`: originating stock-flow network name.
- `stock_names::Vector{Symbol}`: ordered stock identifiers matching state entries `u[1:n]`.
- `flow_names::Vector{Symbol}`: ordered directed flow names.
- `sources::Vector{Int}`, `targets::Vector{Int}`: 1-based source and target stock indices.
- `rates::Vector{Float64}`: per-flow kinetic rate parameters.
- `rate_law::Symbol`: flow kinetics (`:linear`, `:bilinear`, or `:constant`).
- `boundary_inflows::Vector{Float64}`: constant external inflow into each stock.
- `boundary_outflows::Vector{Float64}`: per-capita linear external outflow rate from each stock.
- `custom_flow_laws::Dict{Int, Any}`: optional per-flow index overrides `(u, p, t) -> flux`.
"""
struct StockFlowODE
    name::Symbol
    stock_names::Vector{Symbol}
    flow_names::Vector{Symbol}
    sources::Vector{Int}
    targets::Vector{Int}
    rates::Vector{Float64}
    rate_law::Symbol
    boundary_inflows::Vector{Float64}
    boundary_outflows::Vector{Float64}
    custom_flow_laws::Dict{Int, Any}
end

function _resolve_stock_vector(
        spec,
        stock_names::Vector{Symbol},
        label::AbstractString,
    )::Vector{Float64}
    n = length(stock_names)
    spec === nothing && return zeros(Float64, n)
    if spec isa AbstractVector{<:Real}
        length(spec) == n ||
            throw(ArgumentError("$label length $(length(spec)) != $n"))
        return Float64.(spec)
    elseif spec isa AbstractDict
        out = zeros(Float64, n)
        idx = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(stock_names))
        for (k, v) in spec
            ks = Symbol(k)
            haskey(idx, ks) ||
                throw(ArgumentError("unknown stock :$ks in $label; available: $stock_names"))
            out[idx[ks]] = Float64(v)
        end
        return out
    end
    throw(ArgumentError("$label must be nothing, a length-$n vector, or a Dict{Symbol, <:Real}"))
end

"""
    stockflow_ode_rhs(c::OpenStockFlowCospan;
                      rate_law = :linear,
                      boundary_inflows = nothing,
                      boundary_outflows = nothing,
                      flow_laws = nothing) -> StockFlowODE

Compile an [`OpenStockFlowCospan`](@ref) into an executable [`StockFlowODE`](@ref) vector
field supporting both out-of-place `rhs(u)` and SciML in-place `rhs(du, u, p, t)` calls.

# Kinetics (`rate_law`)
- `:linear` (default): donor-controlled linear stock-flow `flux_k = rate_k * u[src_k]`,
  strictly preserving total stock `∑_i du_i = 0` when boundary inflows/outflows vanish.
- `:bilinear`: consumer–resource mass-action `flux_k = rate_k * u[src_k] * u[tgt_k]`.
- `:constant`: constant steady-state flux `flux_k = rate_k`.

Optional `flow_laws` (a `Dict{Symbol, Function}` mapping flow names to `(u, p, t) -> flux`)
overrides individual flow rate laws while preserving stoichiometric balance `du[src] -= flux`,
`du[tgt] += flux`.
"""
function stockflow_ode_rhs(
        c::OpenStockFlowCospan;
        rate_law::Symbol = :linear,
        boundary_inflows = nothing,
        boundary_outflows = nothing,
        flow_laws::Union{Nothing, AbstractDict} = nothing,
    )::StockFlowODE
    rate_law in (:linear, :bilinear, :constant) ||
        throw(ArgumentError("rate_law must be :linear, :bilinear, or :constant; got :$rate_law"))
    nf = nparts(c.net, :Flow)
    fnames = Symbol[subpart(c.net, f, :fname)::Symbol for f in 1:nf]
    srcs = Int[subpart(c.net, f, :fsrc)::Int for f in 1:nf]
    tgts = Int[subpart(c.net, f, :ftgt)::Int for f in 1:nf]
    rates = Float64[subpart(c.net, f, :rate)::Float64 for f in 1:nf]
    in_vec = _resolve_stock_vector(boundary_inflows, c.stock_names, "boundary_inflows")
    out_vec = _resolve_stock_vector(boundary_outflows, c.stock_names, "boundary_outflows")

    custom = Dict{Int, Any}()
    if flow_laws !== nothing
        f_idx = Dict{Symbol, Int}(nm => k for (k, nm) in enumerate(fnames))
        for (k, fn) in flow_laws
            ks = Symbol(k)
            haskey(f_idx, ks) ||
                throw(ArgumentError("unknown flow :$ks in flow_laws; available: $fnames"))
            custom[f_idx[ks]] = fn
        end
    end
    return StockFlowODE(
        c.name, copy(c.stock_names), fnames, srcs, tgts, rates,
        rate_law, in_vec, out_vec, custom,
    )
end

function (sys::StockFlowODE)(
        du::AbstractVector,
        u::AbstractVector,
        p,
        t::Real,
    )
    n = length(sys.stock_names)
    length(u) == n ||
        throw(DimensionMismatch("state length $(length(u)) != $n stocks"))
    length(du) == n ||
        throw(DimensionMismatch("derivative length $(length(du)) != $n stocks"))
    T = eltype(du)
    @inbounds for i in 1:n
        du[i] = convert(T, sys.boundary_inflows[i]) - convert(T, sys.boundary_outflows[i]) * u[i]
    end
    law = sys.rate_law
    has_custom = !isempty(sys.custom_flow_laws)
    @inbounds for k in eachindex(sys.rates)
        s = sys.sources[k]
        d = sys.targets[k]
        flux = if has_custom && haskey(sys.custom_flow_laws, k)
            convert(T, sys.custom_flow_laws[k](u, p, t))
        elseif law === :linear
            convert(T, sys.rates[k]) * u[s]
        elseif law === :bilinear
            convert(T, sys.rates[k]) * u[s] * u[d]
        else
            convert(T, sys.rates[k])
        end
        du[s] -= flux
        du[d] += flux
    end
    return du
end

(sys::StockFlowODE)(du::AbstractVector, u::AbstractVector) = sys(du, u, nothing, 0.0)

function (sys::StockFlowODE)(u::AbstractVector)
    T = promote_type(Float64, eltype(u))
    du = Vector{T}(undef, length(sys.stock_names))
    fill!(du, zero(T))
    return sys(du, u, nothing, 0.0)
end

function _resolve_species_conductance(
        species::Vector{Symbol},
        species_conductance,
    )::Vector{Float64}
    ns = length(species)
    species_conductance === nothing && return ones(Float64, ns)
    if species_conductance isa Real
        v = Float64(species_conductance)
        (isfinite(v) && v >= 0.0) ||
            throw(ArgumentError("species_conductance must be finite and nonnegative"))
        return fill(v, ns)
    elseif species_conductance isa AbstractVector{<:Real}
        length(species_conductance) == ns ||
            throw(ArgumentError("species_conductance length $(length(species_conductance)) != $ns"))
        out = Float64.(species_conductance)
        all(x -> isfinite(x) && x >= 0.0, out) ||
            throw(ArgumentError("species_conductance entries must be finite and nonnegative"))
        return out
    elseif species_conductance isa AbstractDict
        out = zeros(Float64, ns)
        idx = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(species))
        for (k, v) in species_conductance
            ks = Symbol(k)
            haskey(idx, ks) ||
                throw(ArgumentError("unknown species :$ks in species_conductance; available: $species"))
            vf = Float64(v)
            (isfinite(vf) && vf >= 0.0) ||
                throw(ArgumentError("species_conductance[:$ks] must be finite and nonnegative"))
            out[idx[ks]] = vf
        end
        return out
    end
    throw(ArgumentError("species_conductance must be nothing, a Real, a Vector, or a Dict"))
end

"""
    spatial_laplacian_cospan(corridor::OpenResistorCospan,
                             species::AbstractVector{Symbol};
                             species_conductance = nothing,
                             reduce_to_ports::Bool = false,
                             name::Symbol = :spatial_dispersal) -> OpenStockFlowCospan

Functorially lift an [`OpenResistorCospan`](@ref) spatial resistance/conductance network
into a mass-conserving [`OpenStockFlowCospan`](@ref) of bidirectional diffusive dispersal
flows across patches for each species in `species`.

When `reduce_to_ports = true`, applies Baez–Fong Schur-complement [`kron_reduce`](@ref) to
`corridor` first so internal corridor segments collapse to their exact effective conductance
`G_eff = 1 / R_eff` between boundary patch ports. Under [`stockflow_ode_rhs`](@ref) with
`rate_law = :linear`, the resulting vector field is the exact continuous-time spatial
dispersal Laplacian `du_s = -d_s * L * u_s`.
"""
function spatial_laplacian_cospan(
        corridor::OpenResistorCospan,
        species::AbstractVector{Symbol};
        species_conductance = nothing,
        reduce_to_ports::Bool = false,
        name::Symbol = :spatial_dispersal,
    )::OpenStockFlowCospan
    sp = collect(Symbol, species)
    isempty(sp) && throw(ArgumentError("species must be non-empty"))
    allunique(sp) || throw(ArgumentError("species names must be distinct"))
    d_weights = _resolve_species_conductance(sp, species_conductance)

    eff_cor = reduce_to_ports ? kron_reduce(corridor) : corridor
    pnames = eff_cor.node_names
    np = length(pnames)
    W = eff_cor.conductance

    stocks = Symbol[]
    for pnm in pnames
        for s in sp
            push!(stocks, Symbol(s, :_, pnm))
        end
    end

    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]
    for p in 1:np, q in (p + 1):np
        w_pq = Float64(W[p, q])
        w_pq > 0.0 || continue
        for (si, s) in enumerate(sp)
            rate = d_weights[si] * w_pq
            rate > 0.0 || continue
            sp_p = Symbol(s, :_, pnames[p])
            sp_q = Symbol(s, :_, pnames[q])
            push!(flows, (Symbol(:disp_, s, :_, pnames[p], :_to_, pnames[q]), sp_p, sp_q, rate))
            push!(flows, (Symbol(:disp_, s, :_, pnames[q], :_to_, pnames[p]), sp_q, sp_p, rate))
        end
    end

    left_p = Symbol[Symbol(s, :_, p) for p in eff_cor.left_ports for s in sp]
    right_p = Symbol[Symbol(s, :_, p) for p in eff_cor.right_ports for s in sp]
    return open_stock_flow_cospan(name, stocks, flows; left = left_p, right = right_p, raw = eff_cor)
end

"""
    SpatialStockFlowSystem

Coupled multi-patch dynamical system built by [`couple_spatial_stockflow`](@ref), combining
patch-level [`OpenStockFlowCospan`](@ref)s (or custom nonlinear local ODE RHS functions) with
a continuous-time diffusive dispersal Laplacian derived functorially from an
[`OpenResistorCospan`](@ref).

Callable both out-of-place `sys(u)` (or `sys(u, p, t)`) and in-place `sys(du, u, p, t)`.

# Fields
- `name::Symbol`: composite system identifier.
- `cospan::OpenStockFlowCospan`: full mass-conserving spatial + local stock-flow cospan.
- `patch_names::Vector{Symbol}`: ordered spatial patch names.
- `species_names::Vector{Symbol}`: ordered local stock names per patch.
- `state_names::Vector{Symbol}`: flattened global state names `[sp_patch1..., sp_patch2..., ...]`.
- `patch_laplacian::SparseMatrixCSC{Float64, Int}`: `P × P` corridor graph Laplacian `L = D - W`.
- `dispersal_laplacian::SparseMatrixCSC{Float64, Int}`: `(P*S) × (P*S)` block dispersal Laplacian.
- `species_conductance::Vector{Float64}`: per-species dispersal scaling weights `d_s >= 0`.
- `local_rhs_list::Vector{Any}`: per-patch local ODE RHS callables `(du_patch, u_patch, p_patch, t)`.
"""
struct SpatialStockFlowSystem
    name::Symbol
    cospan::OpenStockFlowCospan
    patch_names::Vector{Symbol}
    species_names::Vector{Symbol}
    state_names::Vector{Symbol}
    patch_laplacian::SparseMatrixCSC{Float64, Int}
    dispersal_laplacian::SparseMatrixCSC{Float64, Int}
    species_conductance::Vector{Float64}
    local_rhs_list::Vector{Any}
end

"""
    couple_spatial_stockflow(patches::AbstractVector{OpenStockFlowCospan},
                             corridor::OpenResistorCospan;
                             species_conductance = nothing,
                             reduce_to_ports::Bool = false,
                             local_rhs = nothing,
                             rate_law::Symbol = :linear,
                             name::Symbol = :coupled_spatial_stockflow) -> SpatialStockFlowSystem

Compose per-patch [`OpenStockFlowCospan`](@ref) models across a spatial
[`OpenResistorCospan`](@ref) corridor into a coupled multi-patch
[`SpatialStockFlowSystem`](@ref) with both categorical stock-flow representation (`cospan`)
and an executable ODE vector field `du = local_rhs(u) - dispersal_laplacian * u`.

- All patches must share the same ordered local `stock_names` (so dispersal aligns stocks
  across patches).
- When `reduce_to_ports = true`, `corridor` is Kron-reduced to its boundary ports before
  extracting the effective graph Laplacian `L = D - W`.
- `local_rhs` may be `nothing` (compiled automatically from each patch's `OpenStockFlowCospan`
  via [`stockflow_ode_rhs`](@ref)), a single callable `(du_p, u_p, p_p, t)` shared across all
  patches, or a length-`P` vector of per-patch callables.
"""
function couple_spatial_stockflow(
        patches::AbstractVector{OpenStockFlowCospan},
        corridor::OpenResistorCospan;
        species_conductance = nothing,
        reduce_to_ports::Bool = false,
        local_rhs = nothing,
        rate_law::Symbol = :linear,
        name::Symbol = :coupled_spatial_stockflow,
    )::SpatialStockFlowSystem
    eff_cor = reduce_to_ports ? kron_reduce(corridor) : corridor
    np = length(eff_cor.node_names)
    length(patches) == np || throw(
        CospanInterfaceError(
            :couple_spatial_stockflow,
            "number of patches ($(length(patches))) must equal corridor node count ($np)"
        )
    )
    np >= 1 || throw(ArgumentError("at least one patch is required"))
    sp = copy(patches[1].stock_names)
    ns = length(sp)
    for k in 2:np
        patches[k].stock_names == sp || throw(
            CospanInterfaceError(
                :couple_spatial_stockflow,
                "patch $k stock_names $(patches[k].stock_names) do not match patch 1 stock_names $sp"
            )
        )
    end
    d_weights = _resolve_species_conductance(sp, species_conductance)
    pnames = copy(eff_cor.node_names)

    # Build combined stocks and flows (local patch flows + bidirectional dispersal flows)
    state_names = Symbol[]
    for pnm in pnames
        for s in sp
            push!(state_names, Symbol(s, :_, pnm))
        end
    end
    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]
    for (pi, patch) in enumerate(patches)
        pnm = pnames[pi]
        for f in parts(patch.net, :Flow)
            u_nm = Symbol(patch.stock_names[subpart(patch.net, f, :fsrc)::Int], :_, pnm)
            v_nm = Symbol(patch.stock_names[subpart(patch.net, f, :ftgt)::Int], :_, pnm)
            fnm = Symbol(subpart(patch.net, f, :fname)::Symbol, :_, pnm)
            push!(flows, (fnm, u_nm, v_nm, subpart(patch.net, f, :rate)::Float64))
        end
    end
    W = eff_cor.conductance
    for p in 1:np, q in (p + 1):np
        w_pq = Float64(W[p, q])
        w_pq > 0.0 || continue
        for (si, s) in enumerate(sp)
            rate = d_weights[si] * w_pq
            rate > 0.0 || continue
            sp_p = Symbol(s, :_, pnames[p])
            sp_q = Symbol(s, :_, pnames[q])
            push!(flows, (Symbol(:disp_, s, :_, pnames[p], :_to_, pnames[q]), sp_p, sp_q, rate))
            push!(flows, (Symbol(:disp_, s, :_, pnames[q], :_to_, pnames[p]), sp_q, sp_p, rate))
        end
    end

    left_p = Symbol[Symbol(s, :_, p) for p in eff_cor.left_ports for s in sp]
    right_p = Symbol[Symbol(s, :_, p) for p in eff_cor.right_ports for s in sp]
    comp = open_stock_flow_cospan(name, state_names, flows; left = left_p, right = right_p)

    # Patch Laplacian L_patch = D - W and full Kronecker block Laplacian L_full = L_patch ⊗ diag(d)
    W_sp = sparse(Float64.(W))
    deg = Float64[sum(view(W_sp, i, :)) for i in 1:np]
    L_patch = spdiagm(0 => deg) - W_sp
    L_disp = kron(L_patch, spdiagm(0 => d_weights))

    rhs_list = Vector{Any}(undef, np)
    if local_rhs === nothing
        for k in 1:np
            rhs_list[k] = stockflow_ode_rhs(patches[k]; rate_law = rate_law)
        end
    elseif local_rhs isa AbstractVector
        length(local_rhs) == np ||
            throw(ArgumentError("local_rhs vector length $(length(local_rhs)) != $np patches"))
        for k in 1:np
            rhs_list[k] = local_rhs[k]
        end
    else
        for k in 1:np
            rhs_list[k] = local_rhs
        end
    end

    return SpatialStockFlowSystem(
        name, comp, pnames, sp, state_names, L_patch, L_disp, d_weights, rhs_list
    )
end

function (sys::SpatialStockFlowSystem)(
        du::AbstractVector,
        u::AbstractVector,
        p,
        t::Real,
    )
    np = length(sys.patch_names)
    ns = length(sys.species_names)
    ntot = np * ns
    length(u) == ntot ||
        throw(DimensionMismatch("state length $(length(u)) != $ntot ($np patches × $ns species)"))
    length(du) == ntot ||
        throw(DimensionMismatch("derivative length $(length(du)) != $ntot"))

    fill!(du, zero(eltype(du)))
    for k in 1:np
        rng = ((k - 1) * ns + 1):(k * ns)
        p_k = (p isa AbstractVector || p isa Tuple) && length(p) == np ? p[k] : p
        sys.local_rhs_list[k](@view(du[rng]), @view(u[rng]), p_k, t)
    end
    # Subtract diffusive Laplacian term: du -= L_disp * u
    mul!(du, sys.dispersal_laplacian, u, -1.0, 1.0)
    return du
end

(sys::SpatialStockFlowSystem)(du::AbstractVector, u::AbstractVector) = sys(du, u, nothing, 0.0)

function (sys::SpatialStockFlowSystem)(u::AbstractVector)
    T = promote_type(Float64, eltype(u))
    du = Vector{T}(undef, length(sys.state_names))
    fill!(du, zero(T))
    return sys(du, u, nothing, 0.0)
end

# ----------------------------------------------------------------------------
# 3. Trait-Stratified Stock-Flow Ports (`stratify_stockflow`)
# ----------------------------------------------------------------------------

function _lookup_trait_multiplier(rate_multipliers, fname::Symbol, trait::Symbol)::Float64
    rate_multipliers === nothing && return 1.0
    if haskey(rate_multipliers, (fname, trait))
        return Float64(rate_multipliers[(fname, trait)])
    elseif haskey(rate_multipliers, trait)
        return Float64(rate_multipliers[trait])
    end
    return 1.0
end

"""
    stratify_stockflow(sf::OpenStockFlowCospan,
                       traits::AbstractVector{Symbol};
                       stratified_stocks = nothing,
                       shared_stocks = nothing,
                       rate_multipliers = nothing,
                       trait_transitions = Tuple{Symbol, Symbol, Symbol, Float64}[],
                       name = Symbol(sf.name, :_stratified)) -> OpenStockFlowCospan

Stratify selected stocks and boundary ports of an [`OpenStockFlowCospan`](@ref) across
discrete `traits` (e.g., `[:wild, :adapted]` strains) while keeping unstratified
`shared_stocks` (such as a shared resource pool `:R` or native competitor `:x2`) unified.

- If `stratified_stocks` is provided and `shared_stocks === nothing`, only stocks in
  `stratified_stocks` are split into `Symbol(stock, :_, trait)` compartments; all other
  stocks remain shared.
- If `shared_stocks` is provided and `stratified_stocks === nothing`, all stocks not in
  `shared_stocks` are stratified.
- If both are `nothing`, every stock in `sf` is stratified.
- Flows between a shared stock and a stratified stock replicate once per trait (allowing
  strain-specific rate scaling via `rate_multipliers`, keyed by `(flow_name, trait)` or
  `trait`); flows between two stratified stocks replicate diagonally (preserving strain
  identity across dispersal ports).
- Optional `trait_transitions` adds intra-stock trait switching tuples
  `(stock, src_trait, tgt_trait, rate)`.
- Preserves exact stoichiometric mass conservation (`is_mass_conserving`).
"""
function stratify_stockflow(
        sf::OpenStockFlowCospan,
        traits::AbstractVector{Symbol};
        stratified_stocks::Union{Nothing, AbstractVector{Symbol}} = nothing,
        shared_stocks::Union{Nothing, AbstractVector{Symbol}} = nothing,
        rate_multipliers::Union{Nothing, AbstractDict} = nothing,
        trait_transitions::AbstractVector{<:Tuple{Symbol, Symbol, Symbol, Real}} =
            Tuple{Symbol, Symbol, Symbol, Float64}[],
        name::Symbol = Symbol(sf.name, :_stratified),
    )::OpenStockFlowCospan
    tr_vec = collect(Symbol, traits)
    isempty(tr_vec) && throw(ArgumentError("traits must be non-empty"))
    allunique(tr_vec) || throw(ArgumentError("traits must be distinct: $tr_vec"))

    known = Set{Symbol}(sf.stock_names)
    strat_set = if stratified_stocks === nothing && shared_stocks === nothing
        copy(known)
    elseif stratified_stocks !== nothing && shared_stocks === nothing
        for s in stratified_stocks
            s in known || throw(ArgumentError("stratified stock :$s not in $(sf.stock_names)"))
        end
        Set{Symbol}(stratified_stocks)
    elseif stratified_stocks === nothing && shared_stocks !== nothing
        for s in shared_stocks
            s in known || throw(ArgumentError("shared stock :$s not in $(sf.stock_names)"))
        end
        setdiff(known, Set{Symbol}(shared_stocks))
    else
        for s in stratified_stocks
            s in known || throw(ArgumentError("stratified stock :$s not in $(sf.stock_names)"))
        end
        for s in shared_stocks
            s in known || throw(ArgumentError("shared stock :$s not in $(sf.stock_names)"))
        end
        ss = Set{Symbol}(stratified_stocks)
        sh = Set{Symbol}(shared_stocks)
        isempty(intersect(ss, sh)) ||
            throw(ArgumentError("stratified_stocks and shared_stocks must be disjoint"))
        ss
    end

    new_stocks = Symbol[]
    for s in sf.stock_names
        if s in strat_set
            for tr in tr_vec
                push!(new_stocks, Symbol(s, :_, tr))
            end
        else
            push!(new_stocks, s)
        end
    end

    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]
    for f in parts(sf.net, :Flow)
        u_nm = sf.stock_names[subpart(sf.net, f, :fsrc)::Int]
        v_nm = sf.stock_names[subpart(sf.net, f, :ftgt)::Int]
        fnm = subpart(sf.net, f, :fname)::Symbol
        r = subpart(sf.net, f, :rate)::Float64
        u_strat = u_nm in strat_set
        v_strat = v_nm in strat_set
        if !u_strat && !v_strat
            push!(flows, (fnm, u_nm, v_nm, r))
        elseif !u_strat && v_strat
            for tr in tr_vec
                m = _lookup_trait_multiplier(rate_multipliers, fnm, tr)
                push!(flows, (Symbol(fnm, :_, tr), u_nm, Symbol(v_nm, :_, tr), r * m))
            end
        elseif u_strat && !v_strat
            for tr in tr_vec
                m = _lookup_trait_multiplier(rate_multipliers, fnm, tr)
                push!(flows, (Symbol(fnm, :_, tr), Symbol(u_nm, :_, tr), v_nm, r * m))
            end
        else
            for tr in tr_vec
                m = _lookup_trait_multiplier(rate_multipliers, fnm, tr)
                push!(flows, (Symbol(fnm, :_, tr), Symbol(u_nm, :_, tr), Symbol(v_nm, :_, tr), r * m))
            end
        end
    end

    tr_set = Set{Symbol}(tr_vec)
    for (s, tr_src, tr_tgt, rate) in trait_transitions
        s in strat_set || throw(ArgumentError("trait transition stock :$s is not stratified"))
        (tr_src in tr_set && tr_tgt in tr_set) ||
            throw(ArgumentError("trait transition ($tr_src -> $tr_tgt) must use traits in $tr_vec"))
        rf = Float64(rate)
        (isfinite(rf) && rf >= 0.0) ||
            throw(ArgumentError("trait transition rate must be finite and nonnegative, got $rate"))
        push!(
            flows,
            (Symbol(:switch_, s, :_, tr_src, :_to_, tr_tgt), Symbol(s, :_, tr_src), Symbol(s, :_, tr_tgt), rf)
        )
    end

    function _expand_ports(pvec::Vector{Symbol})
        out = Symbol[]
        for p in pvec
            if p in strat_set
                for tr in tr_vec
                    push!(out, Symbol(p, :_, tr))
                end
            else
                push!(out, p)
            end
        end
        return out
    end

    return open_stock_flow_cospan(
        name, new_stocks, flows;
        left = _expand_ports(sf.left_ports),
        right = _expand_ports(sf.right_ports),
    )
end

# ----------------------------------------------------------------------------
# 4. OpenEcoEvoCospan & Co-Evolutionary Asymmetry Index
# ----------------------------------------------------------------------------

function _to_float_adaptive_functor(F::DirectionalAdaptiveFunctor)::DirectionalAdaptiveFunctor{Float64}
    F isa DirectionalAdaptiveFunctor{Float64} && return F
    return DirectionalAdaptiveFunctor{Float64}(
        Float64.(F.G), Float64.(F.selection_gradient);
        trait_names = copy(F.trait_names),
        environment = F.environment,
        name = F.name,
    )
end

"""
    OpenEcoEvoCospan <: AbstractOpenEcologicalSystem

Coupled ecological stock-flow and quantitative-genetic open system fibering per-species
[`DirectionalAdaptiveFunctor`](@ref)s over selected stocks of an
[`OpenStockFlowCospan`](@ref), with explicit quantitative-genetic `trait_ports` and an
optional state-dependent selection gradient map `gradient_map(x, z, p, t)`.

Supports `compose`, `otimes` (`⊗`), `dom`, `codom`, `apex`, `feet`, `ports`, `legs`,
[`eco_evo_ode_rhs`](@ref), and [`coevolutionary_asymmetry_index`](@ref).

# Fields
- `name::Symbol`: cospan identifier.
- `stock_flow::OpenStockFlowCospan`: underlying ecological stock-and-flow cospan.
- `species_stocks::Vector{Symbol}`: stocks of `stock_flow` equipped with evolving traits.
- `adaptive_functors::Vector{DirectionalAdaptiveFunctor{Float64}}`: per-species genetic
  covariance and selection-gradient functors matching `species_stocks`.
- `trait_ports::Vector{Symbol}`: exposed quantitative-genetic trait port names.
- `gradient_map::Any`: optional callable `(x, z, p, t) -> Vector{Vector{Float64}}` returning
  state-dependent selection gradients `β_i(x, z, p, t)` for each evolving species (`nothing`
  uses static `F.selection_gradient`).
"""
struct OpenEcoEvoCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    stock_flow::OpenStockFlowCospan
    species_stocks::Vector{Symbol}
    adaptive_functors::Vector{DirectionalAdaptiveFunctor{Float64}}
    trait_ports::Vector{Symbol}
    gradient_map::Any

    function OpenEcoEvoCospan(
            stock_flow::OpenStockFlowCospan,
            adaptive_functors::AbstractVector{<:DirectionalAdaptiveFunctor};
            species_stocks::Union{Nothing, AbstractVector{Symbol}} = nothing,
            trait_ports::Union{Nothing, AbstractVector{Symbol}} = nothing,
            gradient_map = nothing,
            name::Symbol = Symbol(stock_flow.name, :_ecoevo),
        )
        nf = length(adaptive_functors)
        nf >= 1 || throw(ArgumentError("at least one DirectionalAdaptiveFunctor is required"))
        sp_stocks = if species_stocks === nothing
            nf <= length(stock_flow.stock_names) || throw(
                ArgumentError(
                    "got $nf adaptive functors for only $(length(stock_flow.stock_names)) stocks"
                )
            )
            Symbol[stock_flow.stock_names[i] for i in 1:nf]
        else
            length(species_stocks) == nf || throw(
                ArgumentError(
                    "species_stocks length $(length(species_stocks)) != $nf adaptive functors"
                )
            )
            collect(Symbol, species_stocks)
        end
        known = Set{Symbol}(stock_flow.stock_names)
        for s in sp_stocks
            s in known || throw(
                CospanInterfaceError(
                    :OpenEcoEvoCospan,
                    "evolving species stock :$s not found in stock_flow.stock_names $(stock_flow.stock_names)"
                )
            )
        end
        allunique(sp_stocks) ||
            throw(ArgumentError("species_stocks must be distinct: $sp_stocks"))

        functors_f64 = DirectionalAdaptiveFunctor{Float64}[
            _to_float_adaptive_functor(F) for F in adaptive_functors
        ]
        default_tports = Symbol[]
        for (k, sp) in enumerate(sp_stocks)
            for tn in functors_f64[k].trait_names
                push!(default_tports, Symbol(sp, :_, tn))
            end
        end
        tports = trait_ports === nothing ? default_tports : collect(Symbol, trait_ports)
        return new(name, stock_flow, sp_stocks, functors_f64, tports, gradient_map)
    end
end

"""
    open_eco_evo_cospan(stock_flow::OpenStockFlowCospan,
                        adaptive_functors::AbstractVector{<:DirectionalAdaptiveFunctor};
                        species_stocks = nothing,
                        trait_ports = nothing,
                        gradient_map = nothing,
                        name = Symbol(stock_flow.name, :_ecoevo)) -> OpenEcoEvoCospan

Convenience constructor for [`OpenEcoEvoCospan`](@ref), fibering per-species
[`DirectionalAdaptiveFunctor`](@ref)s over stocks of `stock_flow`.
"""
function open_eco_evo_cospan(
        stock_flow::OpenStockFlowCospan,
        adaptive_functors::AbstractVector{<:DirectionalAdaptiveFunctor};
        kwargs...
    )::OpenEcoEvoCospan
    return OpenEcoEvoCospan(stock_flow, adaptive_functors; kwargs...)
end

dom(c::OpenEcoEvoCospan) = EcologyInterface(vcat(c.stock_flow.left_ports, c.trait_ports))
codom(c::OpenEcoEvoCospan) = EcologyInterface(vcat(c.stock_flow.right_ports, c.trait_ports))
apex(c::OpenEcoEvoCospan) = c.stock_flow.net
feet(c::OpenEcoEvoCospan) = (dom(c), codom(c))
ports(c::OpenEcoEvoCospan) = (
    left = copy(c.stock_flow.left_ports),
    right = copy(c.stock_flow.right_ports),
    traits = copy(c.trait_ports),
)
legs(c::OpenEcoEvoCospan) = (
    ecological = legs(c.stock_flow),
    species_stocks = copy(c.species_stocks),
    traits = copy(c.trait_ports),
)

function compose(a::OpenEcoEvoCospan, b::OpenEcoEvoCospan)
    sf_ab = compose(a.stock_flow, b.stock_flow)
    idx_a = Dict(s => i for (i, s) in enumerate(a.stock_flow.stock_names))
    idx_b = Dict(s => i for (i, s) in enumerate(b.stock_flow.stock_names))
    pairs = Tuple{Int, Int}[
        (idx_a[a.stock_flow.right_ports[k]], idx_b[b.stock_flow.left_ports[k]])
            for k in eachindex(a.stock_flow.right_ports)
    ]
    stocks, map_a, map_b = _quotient_partition(
        a.stock_flow.stock_names, b.stock_flow.stock_names, pairs, Set{Symbol}()
    )
    sp_merged = Symbol[]
    fun_merged = DirectionalAdaptiveFunctor{Float64}[]
    seen = Set{Symbol}()
    for (k, s) in enumerate(a.species_stocks)
        s_new = stocks[map_a[idx_a[s]]]
        if !(s_new in seen)
            push!(seen, s_new)
            push!(sp_merged, s_new)
            push!(fun_merged, a.adaptive_functors[k])
        end
    end
    for (k, s) in enumerate(b.species_stocks)
        s_new = stocks[map_b[idx_b[s]]]
        if !(s_new in seen)
            push!(seen, s_new)
            push!(sp_merged, s_new)
            push!(fun_merged, b.adaptive_functors[k])
        end
    end
    return OpenEcoEvoCospan(
        sf_ab, fun_merged;
        species_stocks = sp_merged,
        name = Symbol(a.name, :_, b.name),
    )
end

function otimes(a::OpenEcoEvoCospan, b::OpenEcoEvoCospan)
    sf_ab = otimes(a.stock_flow, b.stock_flow)
    taken = Set(a.stock_flow.stock_names)
    bmap = Dict{Symbol, Symbol}()
    for s in b.stock_flow.stock_names
        cand = s
        k = 2
        while cand in taken
            cand = Symbol(s, :_, k)
            k += 1
        end
        push!(taken, cand)
        bmap[s] = cand
    end
    sp_all = vcat(a.species_stocks, Symbol[bmap[s] for s in b.species_stocks])
    fun_all = vcat(a.adaptive_functors, b.adaptive_functors)
    return OpenEcoEvoCospan(
        sf_ab, fun_all;
        species_stocks = sp_all,
        name = Symbol(a.name, :_x_, b.name),
    )
end

"""
    eco_evo_ode_rhs(c::OpenEcoEvoCospan; eco_rhs = nothing, rate_law = :linear) -> Function

Compile an [`OpenEcoEvoCospan`](@ref) into a coupled ecological + quantitative-genetic
Lande ODE RHS `rhs!(du, u, p = nothing, t = 0.0)` over concatenated state
`u = [x_eco; z_traits]`:

```math
\\dot x = f_{\\text{eco}}(x, z, p, t), \\qquad
\\dot z_i = G_i \\, \\beta_i(x, z, p, t),
```

where `G_i` is species `i`'s genetic covariance matrix from `c.adaptive_functors[i]` and
`β_i` is evaluated from `c.gradient_map(x, z, p, t)` (or static `F.selection_gradient` when
`c.gradient_map === nothing`). When `eco_rhs === nothing`, ecological dynamics are compiled
from `c.stock_flow` via [`stockflow_ode_rhs`](@ref).
"""
function eco_evo_ode_rhs(
        c::OpenEcoEvoCospan;
        eco_rhs = nothing,
        rate_law::Symbol = :linear,
    )::Function
    n_eco = length(c.stock_flow.stock_names)
    n_sp = length(c.adaptive_functors)
    Gs = Matrix{Float64}[copy(F.G) for F in c.adaptive_functors]
    betas_static = Vector{Float64}[copy(F.selection_gradient) for F in c.adaptive_functors]
    trait_dims = Int[length(F.selection_gradient) for F in c.adaptive_functors]
    n_traits = sum(trait_dims)
    trait_offsets = Int[]
    acc = 0
    for d in trait_dims
        push!(trait_offsets, acc)
        acc += d
    end
    default_eco = eco_rhs === nothing ? stockflow_ode_rhs(c.stock_flow; rate_law = rate_law) : nothing
    gmap = c.gradient_map

    return let n_eco = n_eco, n_sp = n_sp, n_traits = n_traits,
            Gs = Gs, betas_static = betas_static, trait_dims = trait_dims,
            trait_offsets = trait_offsets, eco_rhs = eco_rhs,
            default_eco = default_eco, gmap = gmap
        function _eco_evo_rhs!(
                du::AbstractVector,
                u::AbstractVector,
                p = nothing,
                t::Real = 0.0,
            )
            ntot = n_eco + n_traits
            length(u) == ntot ||
                throw(DimensionMismatch("eco-evo state length $(length(u)) != $ntot ($n_eco stocks + $n_traits traits)"))
            length(du) == ntot ||
                throw(DimensionMismatch("eco-evo derivative length $(length(du)) != $ntot"))
            x = @view u[1:n_eco]
            z = @view u[(n_eco + 1):ntot]
            dx = @view du[1:n_eco]
            if eco_rhs !== nothing
                eco_rhs(dx, x, z, p, t)
            else
                default_eco(dx, x, p, t)
            end
            betas = gmap === nothing ? betas_static : gmap(x, z, p, t)
            for i in 1:n_sp
                d_i = trait_dims[i]
                off = n_eco + trait_offsets[i]
                dz_i = @view du[(off + 1):(off + d_i)]
                mul!(dz_i, Gs[i], betas[i])
            end
            return du
        end
    end
end

"""
    coevolutionary_asymmetry_index(F_focal::DirectionalAdaptiveFunctor,
                                   F_native::DirectionalAdaptiveFunctor;
                                   focal_name = F_focal.name,
                                   native_name = F_native.name,
                                   beta_focal = F_focal.selection_gradient,
                                   beta_native = F_native.selection_gradient,
                                   spillover_sensitivity = nothing,
                                   asymmetry_threshold = 1 / 3) -> NamedTuple
    coevolutionary_asymmetry_index(c::OpenEcoEvoCospan;
                                   focal = 1, native = 2,
                                   state = nothing, traits = nothing,
                                   params = nothing, t = 0.0,
                                   spillover_sensitivity = nothing,
                                   asymmetry_threshold = 1 / 3) -> NamedTuple

Quantify asymmetric evolutionary speed and selection feedback between two coupled species
(e.g. an assisted focal species and a slower-evolving native competitor sharing a resource
pool).

Computes directional adaptive variances ``A_i = \\beta_i^{\\top} G_i \\beta_i``, Lande
phenotypic response speeds ``\\|G_i \\beta_i\\|_2``, evolvability traces
``\\mathrm{tr}(G_i)``, adaptive-variance ratio ``A_{\\text{focal}} / A_{\\text{native}}``,
normalised asymmetry index

```math
\\mathcal{A} = \\frac{A_{\\text{focal}} - A_{\\text{native}}}{A_{\\text{focal}} + A_{\\text{native}}} \\in [-1, 1],
```

optional spillover feedback amplification (`asymmetry_index * spillover_sensitivity`), and
flags `displacement_risk = abs(asymmetry_index) > asymmetry_threshold`.
"""
function coevolutionary_asymmetry_index(
        F_focal::DirectionalAdaptiveFunctor,
        F_native::DirectionalAdaptiveFunctor;
        focal_name::Symbol = F_focal.name,
        native_name::Symbol = F_native.name,
        beta_focal::AbstractVector{<:Real} = F_focal.selection_gradient,
        beta_native::AbstractVector{<:Real} = F_native.selection_gradient,
        spillover_sensitivity::Union{Nothing, Real} = nothing,
        asymmetry_threshold::Real = 1.0 / 3.0,
    )
    thresh = Float64(asymmetry_threshold)
    (0.0 <= thresh <= 1.0) ||
        throw(ArgumentError("asymmetry_threshold must lie in [0, 1], got $asymmetry_threshold"))

    Gf = Float64.(F_focal.G)
    Gn = Float64.(F_native.G)
    bf = Float64.(beta_focal)
    bn = Float64.(beta_native)
    length(bf) == size(Gf, 1) ||
        throw(ArgumentError("beta_focal length $(length(bf)) != $(size(Gf, 1))"))
    length(bn) == size(Gn, 1) ||
        throw(ArgumentError("beta_native length $(length(bn)) != $(size(Gn, 1))"))

    a_focal = Float64(directional_adaptive_variance(Gf, bf))
    a_native = Float64(directional_adaptive_variance(Gn, bn))
    speed_focal = norm(Gf * bf)
    speed_native = norm(Gn * bn)
    evo_focal = tr(Gf)
    evo_native = tr(Gn)

    var_ratio = if a_native > 0.0
        a_focal / a_native
    elseif a_focal > 0.0
        Inf
    else
        1.0
    end
    spd_ratio = if speed_native > 0.0
        speed_focal / speed_native
    elseif speed_focal > 0.0
        Inf
    else
        1.0
    end
    denom = a_focal + a_native
    asym = denom > 0.0 ? (a_focal - a_native) / denom : 0.0
    log_r = if a_focal > 0.0 && a_native > 0.0
        log(a_focal / a_native)
    elseif a_focal > a_native
        Inf
    elseif a_focal < a_native
        -Inf
    else
        0.0
    end

    dominant = if a_focal > a_native + 1.0e-12
        focal_name
    elseif a_native > a_focal + 1.0e-12
        native_name
    else
        :symmetric
    end

    fb_amp = spillover_sensitivity === nothing ? 0.0 : asym * Float64(spillover_sensitivity)
    risk = abs(asym) > thresh

    return (
        focal_name = focal_name,
        native_name = native_name,
        adaptive_variance_focal = a_focal,
        adaptive_variance_native = a_native,
        response_speed_focal = speed_focal,
        response_speed_native = speed_native,
        evolvability_focal = evo_focal,
        evolvability_native = evo_native,
        variance_ratio = var_ratio,
        speed_ratio = spd_ratio,
        asymmetry_index = asym,
        log_variance_ratio = log_r,
        feedback_amplification = fb_amp,
        dominant_species = dominant,
        displacement_risk = risk,
    )
end

function _resolve_ecoevo_species_idx(c::OpenEcoEvoCospan, sp)::Int
    if sp isa Integer
        idx = Int(sp)
        (1 <= idx <= length(c.species_stocks)) || throw(BoundsError(c.species_stocks, idx))
        return idx
    elseif sp isa Symbol
        idx = findfirst(==(sp), c.species_stocks)
        idx === nothing &&
            throw(ArgumentError("unknown evolving species :$sp; available: $(c.species_stocks)"))
        return idx
    end
    throw(ArgumentError("species selector must be Int or Symbol, got $(typeof(sp))"))
end

function coevolutionary_asymmetry_index(
        c::OpenEcoEvoCospan;
        focal = 1,
        native = 2,
        state::Union{Nothing, AbstractVector{<:Real}} = nothing,
        traits::Union{Nothing, AbstractVector{<:Real}} = nothing,
        params = nothing,
        t::Real = 0.0,
        spillover_sensitivity::Union{Nothing, Real} = nothing,
        asymmetry_threshold::Real = 1.0 / 3.0,
    )
    i_f = _resolve_ecoevo_species_idx(c, focal)
    i_n = _resolve_ecoevo_species_idx(c, native)
    Ff = c.adaptive_functors[i_f]
    Fn = c.adaptive_functors[i_n]

    bf = Ff.selection_gradient
    bn = Fn.selection_gradient
    if c.gradient_map !== nothing && state !== nothing && traits !== nothing
        betas = c.gradient_map(state, traits, params, t)
        bf = betas[i_f]
        bn = betas[i_n]
    end
    return coevolutionary_asymmetry_index(
        Ff, Fn;
        focal_name = c.species_stocks[i_f],
        native_name = c.species_stocks[i_n],
        beta_focal = bf,
        beta_native = bn,
        spillover_sensitivity = spillover_sensitivity,
        asymmetry_threshold = asymmetry_threshold,
    )
end
