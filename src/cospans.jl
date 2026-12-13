#=
Unified Catlab structured/decorated cospan layer for ecological spatial, reserve,
disturbance, and stock-and-flow networks.

All domain-specific constructors live in weak-dependency extensions (`ext/`) so that
every Wave 1–3 base package remains strictly Catlab-free, GATlab-free, and ACSets-free.
=#

# ----------------------------------------------------------------------------
# Catlab ACSet schemas for open spatial graphs and open stock-and-flow networks
# ----------------------------------------------------------------------------

"""
    SchEcologicalGraph

Catlab `FreeSchema` presentation for weighted ecological graphs (`Node`, `Edge`, `src`,
`tgt`, `nname`, `ename`, `weight`).
"""
@present SchEcologicalGraph(FreeSchema) begin
    Node::Ob
    Edge::Ob
    src::Hom(Edge, Node)
    tgt::Hom(Edge, Node)

    Name::AttrType
    Weight::AttrType
    nname::Attr(Node, Name)
    ename::Attr(Edge, Name)
    weight::Attr(Edge, Weight)
end

"""
    EcologicalGraph

Catlab `ACSet` representing a weighted directed ecological graph (resistor conductances,
watershed drainage reaches, fire travel-time arcs, or reserve parcel adjacencies).
"""
@acset_type EcologicalGraph(SchEcologicalGraph, index = [:src, :tgt])

"""
    SchStockFlow

Catlab `FreeSchema` presentation for ecological stock-and-flow diagrams (`Stock`, `Flow`,
`fsrc`, `ftgt`, `sname`, `fname`, `rate`).
"""
@present SchStockFlow(FreeSchema) begin
    Stock::Ob
    Flow::Ob
    fsrc::Hom(Flow, Stock)
    ftgt::Hom(Flow, Stock)

    Name::AttrType
    Rate::AttrType
    sname::Attr(Stock, Name)
    fname::Attr(Flow, Name)
    rate::Attr(Flow, Rate)
end

"""
    StockFlowNet

Catlab `ACSet` representing a closed/open ecological stock-and-flow diagram (Baez et al.
2023) with typed `Stock` compartments, directed `Flow` arrows, and nonnegative flow rates.
"""
@acset_type StockFlowNet(SchStockFlow, index = [:fsrc, :ftgt])

# ----------------------------------------------------------------------------
# Unified abstract open ecological system interface
# ----------------------------------------------------------------------------

"""
    AbstractOpenEcologicalSystem

Abstract supertype for all Catlab-backed open ecological structured/decorated cospans:
- [`OpenResistorCospan`](@ref) (`LandscapeConnectivity.jl`)
- [`OpenReserveCospan`](@ref) (`ConservationPlanning.jl`)
- [`OpenStockFlowCospan`](@ref) (`EcosystemEnergetics.jl`)
- [`OpenWatershedCospan`](@ref) (`LandscapeDisturbance.jl`)
- [`OpenFireCospan`](@ref) (`LandscapeDisturbance.jl`)
- [`OpenBipartiteCospan`](@ref) (`BipartiteEcologicalNetworks.jl`)
- [`OpenTransferCospan`](@ref) (`EcologicalMetaAnalysis.jl`)
- [`OpenPetriCospan`](@ref) (`LogicalEcologicalNetworks.jl` & native Catlab Petri nets)
- [`OpenKnowledgeGraphCospan`](@ref) (`EcologicalKnowledgeGraphs.jl` typed knowledge graphs & signed `bbnet` networks)

Every subtype supports the unified Catlab interface:
`dom`, `codom`, `apex`, `legs`, `feet`, `ports`, `compose` (also via qualified
`Catlab.Theories.⋅`), `otimes` (`⊗`), and `oapply(uwd, systems)`.
"""
abstract type AbstractOpenEcologicalSystem end

"""
    EcologyInterface

Boundary object (foot) of an [`AbstractOpenEcologicalSystem`](@ref), recording an ordered
vector of named boundary ports.
"""
struct EcologyInterface
    ports::Vector{Symbol}
    function EcologyInterface(ports::AbstractVector{Symbol})
        return new(collect(Symbol, ports))
    end
end

EcologyInterface() = EcologyInterface(Symbol[])
Base.length(x::EcologyInterface) = length(x.ports)
Base.isempty(x::EcologyInterface) = isempty(x.ports)
Base.:(==)(a::EcologyInterface, b::EcologyInterface) = a.ports == b.ports
Base.hash(x::EcologyInterface, h::UInt) = hash(x.ports, hash(:EcologyInterface, h))

munit(::Type{EcologyInterface}) = EcologyInterface()
otimes(a::EcologyInterface, b::EcologyInterface) = EcologyInterface(vcat(a.ports, b.ports))
(⊗)(a::EcologyInterface, b::EcologyInterface) = otimes(a, b)
(⋅)(a::AbstractOpenEcologicalSystem, b::AbstractOpenEcologicalSystem) = compose(a, b)
(⊗)(a::AbstractOpenEcologicalSystem, b::AbstractOpenEcologicalSystem) = otimes(a, b)

# ----------------------------------------------------------------------------
# 1. OpenResistorCospan (Baez-Fong decorated cospan of resistor networks)
# ----------------------------------------------------------------------------

"""
    OpenResistorCospan <: AbstractOpenEcologicalSystem

Catlab-backed Baez–Fong decorated cospan over a symmetric conductance graph `G`:
- `name`: identifier
- `graph`: Catlab [`EcologicalGraph`](@ref) of interior + boundary nodes and conductances
- `conductance`: symmetric sparse conductance matrix `W`
- `node_names`: ordered node labels
- `left_ports`, `right_ports`: ordered boundary port node names (`dom`, `codom`)
- `raw`: optional underlying `LandscapeConnectivity.OpenResistanceNetwork`

Supports `compose`, `otimes` (`⊗`), `oapply(uwd, cospans)`, and [`kron_reduce`](@ref).
"""
struct OpenResistorCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    graph::EcologicalGraph{Symbol, Float64}
    conductance::SparseMatrixCSC{Float64, Int}
    node_names::Vector{Symbol}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    raw::Any
end

function _build_eco_graph(node_names::Vector{Symbol}, W::SparseMatrixCSC{Float64, Int})
    g = EcologicalGraph{Symbol, Float64}()
    for nm in node_names
        add_part!(g, :Node; nname = nm)
    end
    rows, cols, vals = findnz(W)
    for k in eachindex(vals)
        i, j, w = rows[k], cols[k], vals[k]
        if i < j && w > 0.0
            add_part!(
                g, :Edge; src = i, tgt = j,
                ename = Symbol(node_names[i], :_, node_names[j]), weight = w
            )
        end
    end
    return g
end

"""
    open_resistor_cospan(name, conductance, node_names; left, right, raw=nothing) -> OpenResistorCospan

Construct an [`OpenResistorCospan`](@ref) directly from a symmetric nonnegative conductance
matrix (or via the `LandscapeConnectivity` weakdep extension from an `OpenResistanceNetwork`).
"""
function open_resistor_cospan(
        name::Symbol,
        conductance::AbstractMatrix{<:Real},
        node_names::AbstractVector{Symbol};
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[],
        raw = nothing
    )
    n = length(node_names)
    size(conductance) == (n, n) ||
        throw(ArgumentError("conductance must be $n × $n, got $(size(conductance))"))
    W = sparse(Float64.(conductance))
    nm_set = Set(node_names)
    for p in left
        p in nm_set || throw(
            CospanInterfaceError(
                :open_resistor_cospan,
                "left port :$p not in node_names"
            )
        )
    end
    for p in right
        p in nm_set || throw(
            CospanInterfaceError(
                :open_resistor_cospan,
                "right port :$p not in node_names"
            )
        )
    end
    g = _build_eco_graph(collect(Symbol, node_names), W)
    return OpenResistorCospan(
        name, g, W, collect(Symbol, node_names),
        collect(Symbol, left), collect(Symbol, right), raw
    )
end

function open_resistor_cospan(x; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyLandscapeConnectivityExt,
        :open_resistor_cospan, :LandscapeConnectivity
    )
    return ext._open_resistor_cospan_impl(x; kwargs...)
end

dom(c::OpenResistorCospan) = EcologyInterface(c.left_ports)
codom(c::OpenResistorCospan) = EcologyInterface(c.right_ports)
apex(c::OpenResistorCospan) = c.graph
feet(c::OpenResistorCospan) = (dom(c), codom(c))
ports(c::OpenResistorCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function legs(c::OpenResistorCospan)
    idx = Dict(nm => i for (i, nm) in enumerate(c.node_names))
    l_leg = [idx[p] for p in c.left_ports]
    r_leg = [idx[p] for p in c.right_ports]
    return (left = l_leg, right = r_leg)
end

function _glue_resistor_cospans(
        a::OpenResistorCospan, b::OpenResistorCospan,
        pairs::Vector{Tuple{Int, Int}};
        new_left::Vector{Symbol},
        new_right::Vector{Symbol},
        name::Symbol = Symbol(a.name, :_, b.name)
    )
    na = length(a.node_names)
    nb = length(b.node_names)
    # Build pushout identification map via disjoint-set / quotient on 1:(na+nb)
    parent = collect(1:(na + nb))
    function find_root(x)
        while parent[x] != x
            parent[x] = parent[parent[x]]
            x = parent[x]
        end
        return x
    end
    for (ia, ib) in pairs
        ra = find_root(ia)
        rb = find_root(na + ib)
        if ra != rb
            parent[rb] = ra
        end
    end
    roots = Int[]
    root_to_new = Dict{Int, Int}()
    new_names = Symbol[]
    taken = Set{Symbol}()
    for idx in 1:(na + nb)
        r = find_root(idx)
        if !haskey(root_to_new, r)
            push!(roots, r)
            nid = length(roots)
            root_to_new[r] = nid
            base_nm = r <= na ? a.node_names[r] : b.node_names[r - na]
            nm = base_nm
            k = 2
            while nm in taken
                nm = Symbol(base_nm, :_, k)
                k += 1
            end
            push!(taken, nm)
            push!(new_names, nm)
        end
    end
    n_new = length(roots)
    I_idx = Int[]
    J_idx = Int[]
    V_val = Float64[]
    for (offset, W) in ((0, a.conductance), (na, b.conductance))
        rs, cs, vs = findnz(W)
        for k in eachindex(vs)
            u = root_to_new[find_root(offset + rs[k])]
            v = root_to_new[find_root(offset + cs[k])]
            if u != v && vs[k] > 0.0
                push!(I_idx, u)
                push!(J_idx, v)
                push!(V_val, vs[k])
            end
        end
    end
    W_new = sparse(I_idx, J_idx, V_val, n_new, n_new)
    W_new = 0.5 * (W_new + sparse(W_new'))
    # Map port names through quotient
    idx_a = Dict(nm => i for (i, nm) in enumerate(a.node_names))
    idx_b = Dict(nm => i for (i, nm) in enumerate(b.node_names))
    mapped_left = [new_names[root_to_new[find_root(idx_a[p])]] for p in new_left]
    mapped_right = [new_names[root_to_new[find_root(na + idx_b[p])]] for p in new_right]
    return open_resistor_cospan(
        name, W_new, new_names;
        left = mapped_left, right = mapped_right
    )
end

function compose(a::OpenResistorCospan, b::OpenResistorCospan)
    length(a.right_ports) == length(b.left_ports) ||
        throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    idx_a = Dict(nm => i for (i, nm) in enumerate(a.node_names))
    idx_b = Dict(nm => i for (i, nm) in enumerate(b.node_names))
    pairs = [
        (idx_a[a.right_ports[k]], idx_b[b.left_ports[k]])
            for k in eachindex(a.right_ports)
    ]
    return _glue_resistor_cospans(
        a, b, pairs;
        new_left = a.left_ports, new_right = b.right_ports
    )
end

function otimes(a::OpenResistorCospan, b::OpenResistorCospan)
    na = length(a.node_names)
    nb = length(b.node_names)
    n_new = na + nb
    W_new = spzeros(Float64, n_new, n_new)
    W_new[1:na, 1:na] = a.conductance
    W_new[(na + 1):n_new, (na + 1):n_new] = b.conductance
    taken = Set{Symbol}(a.node_names)
    b_mapped = Symbol[]
    b_map = Dict{Symbol, Symbol}()
    for nm in b.node_names
        cand = nm
        k = 2
        while cand in taken
            cand = Symbol(nm, :_, k)
            k += 1
        end
        push!(taken, cand)
        push!(b_mapped, cand)
        b_map[nm] = cand
    end
    new_names = vcat(a.node_names, b_mapped)
    new_left = vcat(a.left_ports, [b_map[p] for p in b.left_ports])
    new_right = vcat(a.right_ports, [b_map[p] for p in b.right_ports])
    return open_resistor_cospan(
        Symbol(a.name, :_x_, b.name), W_new, new_names;
        left = new_left, right = new_right
    )
end

"""
    kron_reduce(c::OpenResistorCospan; keep=nothing) -> OpenResistorCospan

Apply the Baez–Fong Schur-complement (Kron reduction) functor eliminating all interior
nodes while preserving exact pairwise effective resistances between boundary ports.
"""
function kron_reduce(
        c::OpenResistorCospan;
        keep::Union{Nothing, AbstractVector{Symbol}} = nothing
    )
    keep_names = keep === nothing ? unique(vcat(c.left_ports, c.right_ports)) :
        collect(Symbol, keep)
    idx_map = Dict(nm => i for (i, nm) in enumerate(c.node_names))
    B = [idx_map[nm] for nm in keep_names]
    B_set = Set(B)
    I_nodes = [i for i in 1:length(c.node_names) if !(i in B_set)]
    W = Matrix(c.conductance)
    L = Diagonal(vec(sum(W; dims = 2))) - W
    if isempty(I_nodes)
        return open_resistor_cospan(
            Symbol(c.name, :_kron), c.conductance, c.node_names;
            left = c.left_ports, right = c.right_ports
        )
    end
    L_BB = L[B, B]
    L_BI = L[B, I_nodes]
    L_IB = L[I_nodes, B]
    L_II = L[I_nodes, I_nodes]
    L_red = L_BB - L_BI * (pinv(L_II) * L_IB)
    L_red = 0.5 * (L_red + L_red')
    nb = length(B)
    W_red = zeros(Float64, nb, nb)
    for i in 1:nb, j in 1:nb
        if i != j
            W_red[i, j] = max(0.0, -L_red[i, j])
        end
    end
    return open_resistor_cospan(
        Symbol(c.name, :_kron), sparse(W_red), keep_names;
        left = c.left_ports, right = c.right_ports
    )
end

"""
    effective_resistance_matrix(c::OpenResistorCospan) -> Matrix{Float64}

Compute the exact pairwise effective resistance matrix between all nodes of `c` via the
Moore–Penrose pseudoinverse of its graph Laplacian.
"""
function effective_resistance_matrix(c::OpenResistorCospan)
    W = Matrix(c.conductance)
    n = size(W, 1)
    L = Diagonal(vec(sum(W; dims = 2))) - W
    Lp = pinv(L)
    R = zeros(Float64, n, n)
    for i in 1:n, j in 1:n
        R[i, j] = max(0.0, Lp[i, i] + Lp[j, j] - 2.0 * Lp[i, j])
    end
    return R
end

"""
    oapply(uwd::UndirectedWiringDiagram, cospans::AbstractDict{Symbol,<:OpenResistorCospan}) -> OpenResistorCospan

Compose open resistor networks along a Catlab `UndirectedWiringDiagram` (`@relation`),
identifying all ports wired to the same junction and exposing the diagram's outer ports.
"""
function oapply(
        uwd::UndirectedWiringDiagram,
        cospans::AbstractDict{Symbol, <:OpenResistorCospan}
    )
    b_ids = collect(boxes(uwd))
    isempty(b_ids) &&
        throw(CospanInterfaceError(:oapply, "UndirectedWiringDiagram has no boxes"))
    # Collect node offsets per box
    box_cospans = OpenResistorCospan[]
    offsets = Int[]
    total_nodes = 0
    for b in b_ids
        bname = subpart(uwd, b, :name)
        haskey(cospans, bname) ||
            throw(
            CospanInterfaceError(
                :oapply,
                "missing OpenResistorCospan for box :$bname"
            )
        )
        c = cospans[bname]
        push!(box_cospans, c)
        push!(offsets, total_nodes)
        total_nodes += length(c.node_names)
    end
    # Union-find gluing by UWD junctions
    parent = collect(1:total_nodes)
    function find_root(x)
        while parent[x] != x
            parent[x] = parent[parent[x]]
            x = parent[x]
        end
        return x
    end
    junction_rep = Dict{Int, Int}()
    for (bi, b) in enumerate(b_ids)
        c = box_cospans[bi]
        p_all = vcat(c.left_ports, c.right_ports)
        idx_c = Dict(nm => i for (i, nm) in enumerate(c.node_names))
        b_ports = collect(ports(uwd, b))
        length(b_ports) == length(p_all) ||
            throw(
            CospanInterfaceError(
                :oapply,
                "box :$(subpart(uwd, b, :name)) has $(length(b_ports)) UWD ports, " *
                    "expected $(length(p_all)) boundary ports"
            )
        )
        for (k, pid) in enumerate(b_ports)
            j = junction(uwd, pid)
            node_global = offsets[bi] + idx_c[p_all[k]]
            if haskey(junction_rep, j)
                r1 = find_root(junction_rep[j])
                r2 = find_root(node_global)
                r1 != r2 && (parent[r2] = r1)
            else
                junction_rep[j] = node_global
            end
        end
    end
    # Build merged conductance matrix
    root_to_new = Dict{Int, Int}()
    new_names = Symbol[]
    taken = Set{Symbol}()
    for (bi, c) in enumerate(box_cospans)
        for (i, nm) in enumerate(c.node_names)
            r = find_root(offsets[bi] + i)
            if !haskey(root_to_new, r)
                cand = nm
                k = 2
                while cand in taken
                    cand = Symbol(nm, :_, k)
                    k += 1
                end
                push!(taken, cand)
                push!(new_names, cand)
                root_to_new[r] = length(new_names)
            end
        end
    end
    n_new = length(new_names)
    I_idx = Int[]
    J_idx = Int[]
    V_val = Float64[]
    for (bi, c) in enumerate(box_cospans)
        rs, cs, vs = findnz(c.conductance)
        for k in eachindex(vs)
            u = root_to_new[find_root(offsets[bi] + rs[k])]
            v = root_to_new[find_root(offsets[bi] + cs[k])]
            if u != v && vs[k] > 0.0
                push!(I_idx, u)
                push!(J_idx, v)
                push!(V_val, vs[k])
            end
        end
    end
    W_new = sparse(I_idx, J_idx, V_val, n_new, n_new)
    W_new = 0.5 * (W_new + sparse(W_new'))
    outer_ports = Symbol[]
    for op in ports(uwd; outer = true)
        j = junction(uwd, op; outer = true)
        haskey(junction_rep, j) &&
            push!(outer_ports, new_names[root_to_new[find_root(junction_rep[j])]])
    end
    return open_resistor_cospan(
        :uwd_resistor_composite, W_new, new_names;
        left = outer_ports, right = Symbol[]
    )
end

# ----------------------------------------------------------------------------
# 2. OpenReserveCospan (Decorated cospan + lax monoidal Pareto frontier)
# ----------------------------------------------------------------------------

"""
    OpenReserveCospan <: AbstractOpenEcologicalSystem

Catlab-backed decorated cospan over a spatial conservation planning region with boundary
ports (`left_ports`, `right_ports`), optional `ConservationPlanning.OpenConservationRegion`
payload `region`, and optional Pareto budget frontier `frontier::Vector{Tuple{Float64,Float64}}`.
"""
struct OpenReserveCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    graph::EcologicalGraph{Symbol, Float64}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    frontier::Vector{Tuple{Float64, Float64}}
    region::Any
end

dom(c::OpenReserveCospan) = EcologyInterface(c.left_ports)
codom(c::OpenReserveCospan) = EcologyInterface(c.right_ports)
apex(c::OpenReserveCospan) = c.graph
feet(c::OpenReserveCospan) = (dom(c), codom(c))
ports(c::OpenReserveCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))
legs(c::OpenReserveCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

"""
    pareto_minkowski_sum(f1, f2; sense=:max, max_budget=Inf) -> Vector{Tuple{Float64,Float64}}

Exact lax symmetric monoidal product on `(cost, value)` Pareto frontiers: computes the
Minkowski sum `(c1 + c2, v1 + v2)` pruned to non-dominated frontier points.
"""
function pareto_minkowski_sum(
        f1::AbstractVector{<:Tuple{Real, Real}},
        f2::AbstractVector{<:Tuple{Real, Real}};
        sense::Symbol = :max, max_budget::Real = Inf
    )
    pts = Tuple{Float64, Float64}[]
    for (c1, v1) in f1, (c2, v2) in f2
        c = Float64(c1 + c2)
        c <= max_budget || continue
        push!(pts, (c, Float64(v1 + v2)))
    end
    isempty(pts) && return pts
    sort!(pts; by = p -> (p[1], sense === :max ? -p[2] : p[2]))
    pruned = Tuple{Float64, Float64}[]
    for (c, v) in pts
        if isempty(pruned)
            push!(pruned, (c, v))
        else
            _, v_prev = pruned[end]
            better = sense === :max ? (v > v_prev + 1.0e-12) : (v < v_prev - 1.0e-12)
            if better
                if abs(c - pruned[end][1]) <= 1.0e-12
                    pruned[end] = (c, v)
                else
                    push!(pruned, (c, v))
                end
            end
        end
    end
    return pruned
end

"""
    open_reserve_cospan(name, node_names, edges=[]; left, right, frontier, region=nothing) -> OpenReserveCospan
    open_reserve_cospan(region; left_port=nothing, right_port=nothing, frontier=[]) -> OpenReserveCospan

Construct an [`OpenReserveCospan`](@ref) directly or lift a
`ConservationPlanning.OpenConservationRegion` (requires `using ConservationPlanning`).
"""
function open_reserve_cospan(
        name::Symbol,
        node_names::AbstractVector{Symbol},
        edges::AbstractVector{<:Tuple{Symbol, Symbol, Real}} = Tuple{
            Symbol,
            Symbol,
            Float64,
        }[];
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[],
        frontier::AbstractVector{<:Tuple{Real, Real}} = Tuple{
            Float64,
            Float64,
        }[],
        region = nothing
    )
    ns = collect(Symbol, node_names)
    idx = Dict(s => i for (i, s) in enumerate(ns))
    g = EcologicalGraph{Symbol, Float64}()
    for s in ns
        add_part!(g, :Node; nname = s)
    end
    for (u, v, w) in edges
        haskey(idx, u) && haskey(idx, v) &&
            add_part!(
            g, :Edge; src = idx[u], tgt = idx[v],
            ename = Symbol(u, :_, v), weight = Float64(w)
        )
    end
    fr = Tuple{Float64, Float64}[(Float64(c), Float64(v)) for (c, v) in frontier]
    return OpenReserveCospan(
        name, g, collect(Symbol, left), collect(Symbol, right), fr,
        region
    )
end

function open_reserve_cospan(region; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyConservationPlanningExt,
        :open_reserve_cospan, :ConservationPlanning
    )
    return ext._open_reserve_cospan_impl(region; kwargs...)
end

function compose(a::OpenReserveCospan, b::OpenReserveCospan)
    if a.region !== nothing && b.region !== nothing
        ext = _require_ext(
            :CategoricalEcologyConservationPlanningExt,
            :compose, :ConservationPlanning
        )
        return ext._compose_reserve_impl(a, b)
    end
    length(a.right_ports) == length(b.left_ports) ||
        throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    fr = isempty(a.frontier) || isempty(b.frontier) ?
        vcat(a.frontier, b.frontier) : pareto_minkowski_sum(a.frontier, b.frontier)
    na = [subpart(a.graph, i, :nname) for i in parts(a.graph, :Node)]
    nb = [subpart(b.graph, i, :nname) for i in parts(b.graph, :Node)]
    return open_reserve_cospan(
        Symbol(a.name, :_, b.name), unique(vcat(na, nb));
        left = a.left_ports, right = b.right_ports, frontier = fr
    )
end

function otimes(a::OpenReserveCospan, b::OpenReserveCospan)
    if a.region !== nothing && b.region !== nothing
        ext = _require_ext(
            :CategoricalEcologyConservationPlanningExt,
            :otimes, :ConservationPlanning
        )
        return ext._otimes_reserve_impl(a, b)
    end
    fr = isempty(a.frontier) || isempty(b.frontier) ?
        vcat(a.frontier, b.frontier) : pareto_minkowski_sum(a.frontier, b.frontier)
    na = [subpart(a.graph, i, :nname) for i in parts(a.graph, :Node)]
    nb = [subpart(b.graph, i, :nname) for i in parts(b.graph, :Node)]
    return open_reserve_cospan(
        Symbol(a.name, :_x_, b.name), unique(vcat(na, nb));
        left = vcat(a.left_ports, b.left_ports),
        right = vcat(a.right_ports, b.right_ports), frontier = fr
    )
end

# ----------------------------------------------------------------------------
# 3. OpenStockFlowCospan (Baez et al. 2023 open stock-and-flow networks)
# ----------------------------------------------------------------------------

"""
    OpenStockFlowCospan <: AbstractOpenEcologicalSystem

Catlab-backed open stock-and-flow cospan over [`StockFlowNet`](@ref), lifting
`EcosystemEnergetics` `NPZDModel`, `EcopathBalance`, and `FlowNetwork` models into
composable decorated cospans with stoichiometric conservation checks and `SubStoch`
Leontief closure.
"""
struct OpenStockFlowCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    net::StockFlowNet{Symbol, Float64}
    stock_names::Vector{Symbol}
    stoichiometry::Matrix{Float64}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    raw::Any
end

"""
    open_stock_flow_cospan(name, stock_names, flows; left, right, raw=nothing) -> OpenStockFlowCospan

Construct an [`OpenStockFlowCospan`](@ref) from stock names and directed `(fname, src, tgt, rate)`
tuples (or via the `EcosystemEnergetics` weakdep extension from `NPZDModel`, `EcopathBalance`,
or `FlowNetwork`).
"""
function open_stock_flow_cospan(
        name::Symbol,
        stock_names::AbstractVector{Symbol},
        flows::AbstractVector{<:Tuple{Symbol, Symbol, Symbol, Real}};
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[],
        raw = nothing
    )
    sn = collect(Symbol, stock_names)
    idx = Dict(s => i for (i, s) in enumerate(sn))
    for p in left
        haskey(idx, p) || throw(
            CospanInterfaceError(
                :open_stock_flow_cospan,
                "left port :$p not in stocks"
            )
        )
    end
    for p in right
        haskey(idx, p) || throw(
            CospanInterfaceError(
                :open_stock_flow_cospan,
                "right port :$p not in stocks"
            )
        )
    end
    sf = StockFlowNet{Symbol, Float64}()
    for s in sn
        add_part!(sf, :Stock; sname = s)
    end
    S = zeros(Float64, length(sn), length(flows))
    for (k, (fnm, u, v, r)) in enumerate(flows)
        haskey(idx, u) || throw(ArgumentError("flow source :$u not in stock_names"))
        haskey(idx, v) || throw(ArgumentError("flow target :$v not in stock_names"))
        add_part!(sf, :Flow; fsrc = idx[u], ftgt = idx[v], fname = fnm, rate = Float64(r))
        S[idx[u], k] -= 1.0
        S[idx[v], k] += 1.0
    end
    return OpenStockFlowCospan(
        name, sf, sn, S, collect(Symbol, left),
        collect(Symbol, right), raw
    )
end

function open_stock_flow_cospan(model; kwargs...)
    for ext_name in (
            :CategoricalEcologyEcosystemEnergeticsExt,
            :CategoricalEcologyWildlifeEpidemiologyExt,
            :CategoricalEcologyPVAExt,
            :CategoricalEcologyBipartiteNetworksExt,
            :CategoricalEcologyEffectiveSizeExt,
            :CategoricalEcologyLogicalNetworksExt,
        )
        ext = Base.get_extension(CategoricalEcology, ext_name)
        if ext !== nothing && ext._handles_stock_flow(model)
            return ext._open_stock_flow_cospan_impl(model; kwargs...)
        end
    end
    throw(
        MissingEcologyExtensionError(
            :open_stock_flow_cospan,
            :EcosystemEnergetics_or_BipartiteEcologicalNetworks_or_EffectivePopulationSize
        )
    )
end

dom(c::OpenStockFlowCospan) = EcologyInterface(c.left_ports)
codom(c::OpenStockFlowCospan) = EcologyInterface(c.right_ports)
apex(c::OpenStockFlowCospan) = c.net
feet(c::OpenStockFlowCospan) = (dom(c), codom(c))
ports(c::OpenStockFlowCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function legs(c::OpenStockFlowCospan)
    idx = Dict(s => i for (i, s) in enumerate(c.stock_names))
    return (left = [idx[p] for p in c.left_ports], right = [idx[p] for p in c.right_ports])
end

"""
    is_mass_conserving(c::OpenStockFlowCospan; atol=1e-12) -> Bool

Check the stoichiometric cokernel conservation law `1ᵀ S = 0ᵀ` on `c.stoichiometry`.
"""
function is_mass_conserving(c::OpenStockFlowCospan; atol::Real = 1.0e-12)
    isempty(c.stoichiometry) && return true
    col_sums = vec(sum(c.stoichiometry; dims = 1))
    return all(abs(v) <= atol for v in col_sums)
end

function compose(a::OpenStockFlowCospan, b::OpenStockFlowCospan)
    length(a.right_ports) == length(b.left_ports) ||
        throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    # Pushout gluing via index-based union-find on ports, keeping clashing interior stocks distinct
    idx_a = Dict(s => i for (i, s) in enumerate(a.stock_names))
    idx_b = Dict(s => i for (i, s) in enumerate(b.stock_names))
    pairs = Tuple{Int, Int}[
        (idx_a[a.right_ports[k]], idx_b[b.left_ports[k]])
            for k in eachindex(a.right_ports)
    ]
    stocks, map_a, map_b = _quotient_partition(
        a.stock_names, b.stock_names, pairs, Set{Symbol}()
    )
    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]
    for f in parts(a.net, :Flow)
        u = stocks[map_a[subpart(a.net, f, :fsrc)]]
        v = stocks[map_a[subpart(a.net, f, :ftgt)]]
        push!(flows, (subpart(a.net, f, :fname), u, v, subpart(a.net, f, :rate)))
    end
    for f in parts(b.net, :Flow)
        u = stocks[map_b[subpart(b.net, f, :fsrc)]]
        v = stocks[map_b[subpart(b.net, f, :ftgt)]]
        push!(
            flows,
            (
                Symbol(subpart(b.net, f, :fname), :_2), u, v,
                subpart(b.net, f, :rate),
            )
        )
    end
    new_left = Symbol[stocks[map_a[idx_a[p]]] for p in a.left_ports]
    new_right = Symbol[stocks[map_b[idx_b[p]]] for p in b.right_ports]
    return open_stock_flow_cospan(
        Symbol(a.name, :_, b.name), stocks, flows;
        left = new_left, right = new_right
    )
end

function otimes(a::OpenStockFlowCospan, b::OpenStockFlowCospan)
    taken = Set(a.stock_names)
    bmap = Dict{Symbol, Symbol}()
    stocks = copy(a.stock_names)
    for s in b.stock_names
        cand = s
        k = 2
        while cand in taken
            cand = Symbol(s, :_, k)
            k += 1
        end
        push!(taken, cand)
        push!(stocks, cand)
        bmap[s] = cand
    end
    flows = Tuple{Symbol, Symbol, Symbol, Float64}[]
    for f in parts(a.net, :Flow)
        push!(
            flows,
            (
                subpart(a.net, f, :fname),
                a.stock_names[subpart(a.net, f, :fsrc)],
                a.stock_names[subpart(a.net, f, :ftgt)],
                subpart(a.net, f, :rate),
            )
        )
    end
    for f in parts(b.net, :Flow)
        push!(
            flows,
            (
                Symbol(subpart(b.net, f, :fname), :_2),
                bmap[b.stock_names[subpart(b.net, f, :fsrc)]],
                bmap[b.stock_names[subpart(b.net, f, :ftgt)]],
                subpart(b.net, f, :rate),
            )
        )
    end
    new_left = vcat(a.left_ports, [bmap[p] for p in b.left_ports])
    new_right = vcat(a.right_ports, [bmap[p] for p in b.right_ports])
    return open_stock_flow_cospan(
        Symbol(a.name, :_x_, b.name), stocks, flows;
        left = new_left, right = new_right
    )
end

"""
    leontief_morphism(flow_net) -> NamedTuple

Compute the `SubStoch` Leontief closure `(I - G)⁻¹` of an `EcosystemEnergetics.FlowNetwork`
or `EcopathBalance`, returning `(G, leontief, spectral_radius, is_substochastic)`.
Requires `using EcosystemEnergetics`.
"""
function leontief_morphism(flow_net)
    ext = _require_ext(
        :CategoricalEcologyEcosystemEnergeticsExt,
        :leontief_morphism, :EcosystemEnergetics
    )
    return ext._leontief_morphism_impl(flow_net)
end

# ----------------------------------------------------------------------------
# 4. OpenWatershedCospan & OpenFireCospan (LandscapeDisturbance.jl)
# ----------------------------------------------------------------------------

"""
    OpenWatershedCospan <: AbstractOpenEcologicalSystem

Catlab-backed decorated cospan of a dendritic watershed drainage DAG (`headwater` left
ports flowing to `outlet` right ports), preserving exact Strahler order and drainage mass
conservation under `compose` and `otimes` (`⊗`).
"""
struct OpenWatershedCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    graph::EcologicalGraph{Symbol, Float64}
    node_names::Vector{Symbol}
    edges::Vector{Tuple{Symbol, Symbol, Float64}}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    raw::Any
end

"""
    open_watershed_cospan(name, node_names, edges; left, right, raw=nothing) -> OpenWatershedCospan
    open_watershed_cospan(stream_net; name=:watershed) -> OpenWatershedCospan

Construct an [`OpenWatershedCospan`](@ref) directly or lift a
`LandscapeDisturbance.StreamNetwork` (requires `using LandscapeDisturbance`).
"""
function open_watershed_cospan(
        name::Symbol,
        node_names::AbstractVector{Symbol},
        edges::AbstractVector{<:Tuple{Symbol, Symbol, Real}};
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[],
        raw = nothing
    )
    ns = collect(Symbol, node_names)
    idx = Dict(s => i for (i, s) in enumerate(ns))
    g = EcologicalGraph{Symbol, Float64}()
    for s in ns
        add_part!(g, :Node; nname = s)
    end
    ev = Tuple{Symbol, Symbol, Float64}[]
    for (u, v, w) in edges
        haskey(idx, u) || throw(ArgumentError("watershed node :$u missing"))
        haskey(idx, v) || throw(ArgumentError("watershed node :$v missing"))
        add_part!(
            g, :Edge; src = idx[u], tgt = idx[v], ename = Symbol(u, :_to_, v),
            weight = Float64(w)
        )
        push!(ev, (u, v, Float64(w)))
    end
    return OpenWatershedCospan(
        name, g, ns, ev, collect(Symbol, left),
        collect(Symbol, right), raw
    )
end

function open_watershed_cospan(stream_net; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyLandscapeDisturbanceExt,
        :open_watershed_cospan, :LandscapeDisturbance
    )
    return ext._open_watershed_cospan_impl(stream_net; kwargs...)
end

dom(c::OpenWatershedCospan) = EcologyInterface(c.left_ports)
codom(c::OpenWatershedCospan) = EcologyInterface(c.right_ports)
apex(c::OpenWatershedCospan) = c.graph
feet(c::OpenWatershedCospan) = (dom(c), codom(c))
ports(c::OpenWatershedCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))
legs(c::OpenWatershedCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function compose(a::OpenWatershedCospan, b::OpenWatershedCospan)
    length(a.right_ports) == length(b.left_ports) ||
        throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    idx_a = Dict(s => i for (i, s) in enumerate(a.node_names))
    idx_b = Dict(s => i for (i, s) in enumerate(b.node_names))
    pairs = Tuple{Int, Int}[
        (idx_a[a.right_ports[k]], idx_b[b.left_ports[k]])
            for k in eachindex(a.right_ports)
    ]
    nodes, map_a, map_b = _quotient_partition(
        a.node_names, b.node_names, pairs, Set{Symbol}()
    )
    edges = Tuple{Symbol, Symbol, Float64}[
        (nodes[map_a[idx_a[u]]], nodes[map_a[idx_a[v]]], w)
            for (u, v, w) in a.edges
    ]
    for (u, v, w) in b.edges
        push!(edges, (nodes[map_b[idx_b[u]]], nodes[map_b[idx_b[v]]], w))
    end
    new_left = Symbol[nodes[map_a[idx_a[p]]] for p in a.left_ports]
    new_right = Symbol[nodes[map_b[idx_b[p]]] for p in b.right_ports]
    return open_watershed_cospan(
        Symbol(a.name, :_, b.name), nodes, edges;
        left = new_left, right = new_right
    )
end

function otimes(a::OpenWatershedCospan, b::OpenWatershedCospan)
    taken = Set(a.node_names)
    bmap = Dict{Symbol, Symbol}()
    nodes = copy(a.node_names)
    for s in b.node_names
        cand = s
        k = 2
        while cand in taken
            cand = Symbol(s, :_, k)
            k += 1
        end
        push!(taken, cand)
        push!(nodes, cand)
        bmap[s] = cand
    end
    edges = vcat(a.edges, [(bmap[u], bmap[v], w) for (u, v, w) in b.edges])
    new_left = vcat(a.left_ports, [bmap[p] for p in b.left_ports])
    new_right = vcat(a.right_ports, [bmap[p] for p in b.right_ports])
    return open_watershed_cospan(
        Symbol(a.name, :_x_, b.name), nodes, edges;
        left = new_left, right = new_right
    )
end

"""
    OpenFireCospan <: AbstractOpenEcologicalSystem

Catlab-backed asymmetric tropical MTT fire-arrival cospan over a weighted directed
travel-time graph `G` (`left_ports` = ignition boundary, `right_ports` = exit boundary).
"""
struct OpenFireCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    graph::EcologicalGraph{Symbol, Float64}
    node_names::Vector{Symbol}
    travel_times::Matrix{Float64}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    raw::Any
end

"""
    open_fire_cospan(name, node_names, travel_times; left, right, raw=nothing) -> OpenFireCospan
    open_fire_cospan(fire_landscape; wind_speed=5.0, wind_dir=0.0, directions=8, ...) -> OpenFireCospan

Construct an [`OpenFireCospan`](@ref) directly or lift a
`LandscapeDisturbance.FireLandscape` (requires `using LandscapeDisturbance`).
"""
function open_fire_cospan(
        name::Symbol,
        node_names::AbstractVector{Symbol},
        travel_times::AbstractMatrix{<:Real};
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[],
        raw = nothing
    )
    ns = collect(Symbol, node_names)
    n = length(ns)
    size(travel_times) == (n, n) ||
        throw(ArgumentError("travel_times must be $n × $n, got $(size(travel_times))"))
    T = Float64.(travel_times)
    g = EcologicalGraph{Symbol, Float64}()
    for s in ns
        add_part!(g, :Node; nname = s)
    end
    for i in 1:n, j in 1:n
        if i != j && isfinite(T[i, j])
            add_part!(
                g, :Edge; src = i, tgt = j, ename = Symbol(ns[i], :_to_, ns[j]),
                weight = T[i, j]
            )
        end
    end
    return OpenFireCospan(
        name, g, ns, T, collect(Symbol, left),
        collect(Symbol, right), raw
    )
end

function open_fire_cospan(fire_landscape; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyLandscapeDisturbanceExt,
        :open_fire_cospan, :LandscapeDisturbance
    )
    return ext._open_fire_cospan_impl(fire_landscape; kwargs...)
end

dom(c::OpenFireCospan) = EcologyInterface(c.left_ports)
codom(c::OpenFireCospan) = EcologyInterface(c.right_ports)
apex(c::OpenFireCospan) = c.graph
feet(c::OpenFireCospan) = (dom(c), codom(c))
ports(c::OpenFireCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))
legs(c::OpenFireCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function compose(a::OpenFireCospan, b::OpenFireCospan)
    length(a.right_ports) == length(b.left_ports) ||
        throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    idx_a = Dict(s => i for (i, s) in enumerate(a.node_names))
    idx_b = Dict(s => i for (i, s) in enumerate(b.node_names))
    pairs = Tuple{Int, Int}[
        (idx_a[a.right_ports[k]], idx_b[b.left_ports[k]])
            for k in eachindex(a.right_ports)
    ]
    nodes, map_a, map_b = _quotient_partition(
        a.node_names, b.node_names, pairs, Set{Symbol}()
    )
    n = length(nodes)
    T = fill(Inf, n, n)
    for i in 1:n
        T[i, i] = 0.0
    end
    for i in eachindex(a.node_names), j in eachindex(a.node_names)
        mi, mj = map_a[i], map_a[j]
        T[mi, mj] = min(T[mi, mj], a.travel_times[i, j])
    end
    for i in eachindex(b.node_names), j in eachindex(b.node_names)
        mi, mj = map_b[i], map_b[j]
        T[mi, mj] = min(T[mi, mj], b.travel_times[i, j])
    end
    new_left = Symbol[nodes[map_a[idx_a[p]]] for p in a.left_ports]
    new_right = Symbol[nodes[map_b[idx_b[p]]] for p in b.right_ports]
    return open_fire_cospan(
        Symbol(a.name, :_, b.name), nodes, T;
        left = new_left, right = new_right
    )
end

function otimes(a::OpenFireCospan, b::OpenFireCospan)
    na = length(a.node_names)
    nb = length(b.node_names)
    taken = Set(a.node_names)
    bmap = Dict{Symbol, Symbol}()
    nodes = copy(a.node_names)
    for s in b.node_names
        cand = s
        k = 2
        while cand in taken
            cand = Symbol(s, :_, k)
            k += 1
        end
        push!(taken, cand)
        push!(nodes, cand)
        bmap[s] = cand
    end
    T = fill(Inf, na + nb, na + nb)
    T[1:na, 1:na] = a.travel_times
    T[(na + 1):(na + nb), (na + 1):(na + nb)] = b.travel_times
    new_left = vcat(a.left_ports, [bmap[p] for p in b.left_ports])
    new_right = vcat(a.right_ports, [bmap[p] for p in b.right_ports])
    return open_fire_cospan(
        Symbol(a.name, :_x_, b.name), nodes, T;
        left = new_left, right = new_right
    )
end

# ----------------------------------------------------------------------------
# 5. OpenBipartiteCospan (BipartiteEcologicalNetworks.jl)
# ----------------------------------------------------------------------------

"""
    OpenBipartiteCospan <: AbstractOpenEcologicalSystem

Catlab-backed structured cospan of a weighted bipartite ecological interaction network
(e.g. plant–pollinator, seed-dispersal, or host–parasitoid webs) with distinct row-guild
and column-guild species sets, nonnegative interaction weight matrix `weights::Matrix{Float64}`,
and boundary species feet (`left_ports`, `right_ports`).

Supports bipartite-preserving sequential gluing `compose`, parallel monoidal product
`otimes` (`⊗`), [`barber_modularity_audit`](@ref), and [`mutualistic_feasibility_cone`](@ref).
"""
struct OpenBipartiteCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    graph::EcologicalGraph{Symbol, Float64}
    row_species::Vector{Symbol}
    col_species::Vector{Symbol}
    weights::Matrix{Float64}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    row_guild::Symbol
    col_guild::Symbol
    raw::Any
end

function _build_bipartite_eco_graph(
        row_species::Vector{Symbol},
        col_species::Vector{Symbol},
        W::Matrix{Float64}
    )
    R, C = size(W)
    g = EcologicalGraph{Symbol, Float64}()
    for nm in row_species
        add_part!(g, :Node; nname = nm)
    end
    for nm in col_species
        add_part!(g, :Node; nname = nm)
    end
    for i in 1:R, j in 1:C
        if W[i, j] > 0.0
            add_part!(
                g, :Edge; src = i, tgt = R + j,
                ename = Symbol(row_species[i], :_to_, col_species[j]),
                weight = W[i, j]
            )
        end
    end
    return g
end

"""
    open_bipartite_cospan(name, weights, row_species, col_species;
                          left=row_species, right=col_species,
                          row_guild=:plants, col_guild=:pollinators,
                          raw=nothing) -> OpenBipartiteCospan
    open_bipartite_cospan(net; kwargs...) -> OpenBipartiteCospan

Construct an [`OpenBipartiteCospan`](@ref) directly from a nonnegative `R × C` interaction
weight matrix and disjoint row/column species labels, or lift a
`BipartiteEcologicalNetworks.BipartiteNetwork` / `WeightedBipartiteNetwork` (requires
`using BipartiteEcologicalNetworks`).
"""
function open_bipartite_cospan(
        name::Symbol,
        weights::AbstractMatrix{<:Real},
        row_species::AbstractVector{Symbol},
        col_species::AbstractVector{Symbol};
        left::AbstractVector{Symbol} = collect(Symbol, row_species),
        right::AbstractVector{Symbol} = collect(Symbol, col_species),
        row_guild::Symbol = :plants,
        col_guild::Symbol = :pollinators,
        raw = nothing
    )
    R, C = size(weights)
    (R > 0 && C > 0) || throw(ArgumentError("weights matrix must be non-empty"))
    length(row_species) == R ||
        throw(ArgumentError("row_species length $(length(row_species)) != $R"))
    length(col_species) == C ||
        throw(ArgumentError("col_species length $(length(col_species)) != $C"))
    rs = collect(Symbol, row_species)
    cs = collect(Symbol, col_species)
    length(unique(rs)) == R || throw(ArgumentError("row_species must be unique"))
    length(unique(cs)) == C || throw(ArgumentError("col_species must be unique"))
    isempty(intersect(rs, cs)) ||
        throw(ArgumentError("row_species and col_species must be disjoint for a bipartite cospan"))
    W = Matrix{Float64}(weights)
    all(v -> isfinite(v) && v >= 0.0, W) ||
        throw(ArgumentError("bipartite weights must be finite and non-negative"))
    all_sp = union(Set(rs), Set(cs))
    for p in left
        p in all_sp || throw(
            CospanInterfaceError(
                :open_bipartite_cospan,
                "left port :$p not in row_species or col_species"
            )
        )
    end
    for p in right
        p in all_sp || throw(
            CospanInterfaceError(
                :open_bipartite_cospan,
                "right port :$p not in row_species or col_species"
            )
        )
    end
    g = _build_bipartite_eco_graph(rs, cs, W)
    return OpenBipartiteCospan(
        name, g, rs, cs, W, collect(Symbol, left),
        collect(Symbol, right), row_guild, col_guild, raw
    )
end

function open_bipartite_cospan(net; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyBipartiteNetworksExt,
        :open_bipartite_cospan, :BipartiteEcologicalNetworks
    )
    return ext._open_bipartite_cospan_impl(net; kwargs...)
end

dom(c::OpenBipartiteCospan) = EcologyInterface(c.left_ports)
codom(c::OpenBipartiteCospan) = EcologyInterface(c.right_ports)
apex(c::OpenBipartiteCospan) = c.graph
feet(c::OpenBipartiteCospan) = (dom(c), codom(c))
ports(c::OpenBipartiteCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function legs(c::OpenBipartiteCospan)
    all_nodes = vcat(c.row_species, c.col_species)
    idx = Dict(nm => i for (i, nm) in enumerate(all_nodes))
    return (left = [idx[p] for p in c.left_ports], right = [idx[p] for p in c.right_ports])
end

function _quotient_partition(
        names_a::Vector{Symbol}, names_b::Vector{Symbol},
        pairs::Vector{Tuple{Int, Int}}, taken::Set{Symbol}
    )
    na = length(names_a)
    nb = length(names_b)
    parent = collect(1:(na + nb))
    function find_root(x)
        while parent[x] != x
            parent[x] = parent[parent[x]]
            x = parent[x]
        end
        return x
    end
    for (ia, ib) in pairs
        ra = find_root(ia)
        rb = find_root(na + ib)
        ra != rb && (parent[rb] = ra)
    end
    root_to_new = Dict{Int, Int}()
    new_names = Symbol[]
    for idx in 1:(na + nb)
        r = find_root(idx)
        if !haskey(root_to_new, r)
            base_nm = r <= na ? names_a[r] : names_b[r - na]
            cand = base_nm
            k = 2
            while cand in taken
                cand = Symbol(base_nm, :_, k)
                k += 1
            end
            push!(taken, cand)
            push!(new_names, cand)
            root_to_new[r] = length(new_names)
        end
    end
    map_a = [root_to_new[find_root(i)] for i in 1:na]
    map_b = [root_to_new[find_root(na + j)] for j in 1:nb]
    return new_names, map_a, map_b
end

function compose(a::OpenBipartiteCospan, b::OpenBipartiteCospan)
    length(a.right_ports) == length(b.left_ports) ||
        throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    r_idx_a = Dict(nm => i for (i, nm) in enumerate(a.row_species))
    c_idx_a = Dict(nm => j for (j, nm) in enumerate(a.col_species))
    r_idx_b = Dict(nm => i for (i, nm) in enumerate(b.row_species))
    c_idx_b = Dict(nm => j for (j, nm) in enumerate(b.col_species))

    # Determine whether gluing preserves bipartition directly or flips b's bipartition
    parities = Bool[]
    for k in eachindex(a.right_ports)
        pa_row = haskey(r_idx_a, a.right_ports[k])
        pb_row = haskey(r_idx_b, b.left_ports[k])
        push!(parities, pa_row == pb_row)
    end
    flip_b = if isempty(parities) || all(parities)
        false
    elseif all(!, parities)
        true
    else
        throw(
            CospanInterfaceError(
                :compose,
                "gluing interface mixes same-guild and cross-guild ports, violating bipartite structure"
            )
        )
    end

    b_rows = flip_b ? b.col_species : b.row_species
    b_cols = flip_b ? b.row_species : b.col_species
    b_W = flip_b ? Matrix{Float64}(transpose(b.weights)) : b.weights
    r_idx_b_eff = Dict(nm => i for (i, nm) in enumerate(b_rows))
    c_idx_b_eff = Dict(nm => j for (j, nm) in enumerate(b_cols))

    row_pairs = Tuple{Int, Int}[]
    col_pairs = Tuple{Int, Int}[]
    for k in eachindex(a.right_ports)
        pa = a.right_ports[k]
        pb = b.left_ports[k]
        if haskey(r_idx_a, pa)
            push!(row_pairs, (r_idx_a[pa], r_idx_b_eff[pb]))
        else
            push!(col_pairs, (c_idx_a[pa], c_idx_b_eff[pb]))
        end
    end

    taken = Set{Symbol}()
    new_rows, map_ra, map_rb = _quotient_partition(a.row_species, b_rows, row_pairs, taken)
    new_cols, map_ca, map_cb = _quotient_partition(a.col_species, b_cols, col_pairs, taken)

    W_new = zeros(Float64, length(new_rows), length(new_cols))
    for i in axes(a.weights, 1), j in axes(a.weights, 2)
        W_new[map_ra[i], map_ca[j]] += a.weights[i, j]
    end
    for i in axes(b_W, 1), j in axes(b_W, 2)
        W_new[map_rb[i], map_cb[j]] += b_W[i, j]
    end

    mapped_left = Symbol[
        haskey(r_idx_a, p) ? new_rows[map_ra[r_idx_a[p]]] :
            new_cols[map_ca[c_idx_a[p]]] for p in a.left_ports
    ]
    mapped_right = Symbol[
        haskey(r_idx_b_eff, p) ? new_rows[map_rb[r_idx_b_eff[p]]] :
            new_cols[map_cb[c_idx_b_eff[p]]] for p in b.right_ports
    ]
    return open_bipartite_cospan(
        Symbol(a.name, :_, b.name), W_new, new_rows, new_cols;
        left = mapped_left, right = mapped_right,
        row_guild = a.row_guild, col_guild = a.col_guild
    )
end

function otimes(a::OpenBipartiteCospan, b::OpenBipartiteCospan)
    taken = Set{Symbol}(vcat(a.row_species, a.col_species))
    b_map = Dict{Symbol, Symbol}()
    function disambig(nm::Symbol)
        cand = nm
        k = 2
        while cand in taken
            cand = Symbol(nm, :_, k)
            k += 1
        end
        push!(taken, cand)
        b_map[nm] = cand
        return cand
    end
    b_rows = Symbol[disambig(nm) for nm in b.row_species]
    b_cols = Symbol[disambig(nm) for nm in b.col_species]
    Ra, Ca = size(a.weights)
    Rb, Cb = size(b.weights)
    W_new = zeros(Float64, Ra + Rb, Ca + Cb)
    W_new[1:Ra, 1:Ca] .= a.weights
    W_new[(Ra + 1):(Ra + Rb), (Ca + 1):(Ca + Cb)] .= b.weights
    new_rows = vcat(a.row_species, b_rows)
    new_cols = vcat(a.col_species, b_cols)
    new_left = vcat(a.left_ports, [b_map[p] for p in b.left_ports])
    new_right = vcat(a.right_ports, [b_map[p] for p in b.right_ports])
    return open_bipartite_cospan(
        Symbol(a.name, :_x_, b.name), W_new, new_rows, new_cols;
        left = new_left, right = new_right,
        row_guild = a.row_guild, col_guild = a.col_guild
    )
end

"""
    barber_modularity_audit(W::AbstractMatrix{<:Real}, row_modules, col_modules; atol=...) -> NamedTuple
    barber_modularity_audit(c::OpenBipartiteCospan, row_modules, col_modules; atol=1e-12) -> NamedTuple

Audit Barber's (2007) bipartite null-model balance (`∑_j B_{ij} = 0`, `∑_i B_{ij} = 0`,
`∑_{i,j} B_{ij} = 0`), trivial single-module modularity (`Q_B = 0`), and exact modularity
bounds (`-1 ≤ Q_B ≤ 1`) for matrix `W` or [`OpenBipartiteCospan`](@ref) `c`. Preserves exact
`Rational{BigInt}` arithmetic when given `Integer` or `Rational` entries.
"""
function barber_modularity_audit(
        W::AbstractMatrix{T},
        row_modules::AbstractVector{<:Integer},
        col_modules::AbstractVector{<:Integer};
        atol::Real = (T <: Rational || T <: Integer) ? 0 : 1.0e-12
    ) where {T <: Real}
    R, C = size(W)
    (R > 0 && C > 0) || throw(ArgumentError("matrix must be non-empty"))
    length(row_modules) == R ||
        throw(ArgumentError("row_modules length $(length(row_modules)) != $R"))
    length(col_modules) == C ||
        throw(ArgumentError("col_modules length $(length(col_modules)) != $C"))
    S = (T <: Rational || T <: Integer) ? Rational{BigInt} : Float64
    M = S[S(W[i, j]) for i in 1:R, j in 1:C]
    all(>=(zero(S)), M) || throw(ArgumentError("bipartite weights must be non-negative"))
    m = sum(M)
    m > zero(S) ||
        throw(ArgumentError("total bipartite interaction weight must be positive"))
    rs = S[sum(M[i, :]) for i in 1:R]
    cs = S[sum(M[:, j]) for j in 1:C]
    B = S[M[i, j] - (rs[i] * cs[j]) / m for i in 1:R, j in 1:C]
    max_row_err = maximum(abs(sum(B[i, :])) for i in 1:R)
    max_col_err = maximum(abs(sum(B[:, j])) for j in 1:C)
    tot_err = abs(sum(B))
    acc = zero(S)
    for i in 1:R, j in 1:C
        row_modules[i] == col_modules[j] && (acc += B[i, j])
    end
    Q_B = acc / m
    trivial_Q = sum(B) / m
    null_ok = (max_row_err <= atol) && (max_col_err <= atol) && (tot_err <= atol)
    bounds_ok = (-one(S) - atol <= Q_B <= one(S) + atol)
    return (
        total_weight = m, barber_matrix = B, modularity = Q_B,
        max_row_sum_err = max_row_err, max_col_sum_err = max_col_err,
        total_sum_err = tot_err, trivial_modularity = trivial_Q,
        null_balanced = null_ok, in_bounds = bounds_ok,
    )
end

function barber_modularity_audit(
        c::OpenBipartiteCospan,
        row_modules::AbstractVector{<:Integer},
        col_modules::AbstractVector{<:Integer};
        atol::Real = 1.0e-12
    )
    return barber_modularity_audit(c.weights, row_modules, col_modules; atol = atol)
end

"""
    mutualistic_feasibility_cone(M::AbstractMatrix{<:Real}; r=nothing, atol=1e-10) -> NamedTuple
    mutualistic_feasibility_cone(c::OpenBipartiteCospan; beta_intra=1.0, beta_inter=0.1,
                                 gamma0=0.2, delta=0.5, alpha=nothing) -> NamedTuple
    mutualistic_feasibility_cone(x; kwargs...) -> NamedTuple

Extract the linear mutualistic feasibility cone `{r | ∃ x > 0, (-M) x = r}` spanned by the
columns of `V = -M`, compute the unit cone centroid, verify linear feasibility `x* = -M⁻¹ r > 0`
and positive conic closure, or delegate to `BipartiteEcologicalNetworks.mutualistic_feasibility_domain`
when called on a `MutualisticModel`, `MutualisticODEParams`, or `AbstractBipartiteNetwork`
(requires `using BipartiteEcologicalNetworks`).
"""
function mutualistic_feasibility_cone(
        M::AbstractMatrix{<:Real};
        r::Union{Nothing, AbstractVector{<:Real}} = nothing,
        atol::Real = 1.0e-10
    )
    S, S2 = size(M)
    (S > 0 && S == S2) ||
        throw(ArgumentError("effective matrix M must be non-empty square"))
    Mf = Matrix{Float64}(M)
    V = -Mf
    V_hat = similar(V)
    for j in 1:S
        nj = norm(@view V[:, j])
        V_hat[:, j] = nj > atol ? V[:, j] ./ nj : zeros(Float64, S)
    end
    c_raw = vec(sum(V_hat; dims = 2))
    cn = norm(c_raw)
    centroid = cn > atol ? c_raw ./ cn : zeros(Float64, S)
    r_vec = r === nothing ? centroid : Float64.(collect(r))
    length(r_vec) == S || throw(ArgumentError("r length $(length(r_vec)) != $S"))
    F = lu(Mf; check = false)
    x_eq = issuccess(F) ? -(F \ r_vec) : fill(NaN, S)
    feas = issuccess(F) && all(>(Float64(atol)), x_eq)
    dyn_stable = all(ev -> real(ev) < -Float64(atol), eigvals(Mf))
    return (
        spanning_vectors = V, normalized_generators = V_hat, centroid = centroid,
        equilibrium = x_eq, is_feasible_linear = feas, is_dynamically_stable = dyn_stable,
        effective_matrix = Mf,
    )
end

function mutualistic_feasibility_cone(
        c::OpenBipartiteCospan;
        beta_intra::Real = 1.0, beta_inter::Real = 0.1,
        gamma0::Real = 0.2, delta::Real = 0.5,
        alpha::Union{Nothing, AbstractVector{<:Real}} = nothing
    )
    R, C = size(c.weights)
    S = R + C
    M = zeros(Float64, S, S)
    for i in 1:R, k in 1:R
        M[i, k] = -(i == k ? Float64(beta_intra) : Float64(beta_inter))
    end
    for j in 1:C, l in 1:C
        M[R + j, R + l] = -(j == l ? Float64(beta_intra) : Float64(beta_inter))
    end
    rdeg = [count(>(0.0), view(c.weights, i, :)) for i in 1:R]
    cdeg = [count(>(0.0), view(c.weights, :, j)) for j in 1:C]
    nz = filter(>(0.0), vec(c.weights))
    scale = isempty(nz) ? 1.0 : (sum(nz) / length(nz))
    for i in 1:R, j in 1:C
        if c.weights[i, j] > 0.0
            w_eff = c.weights[i, j] / scale
            M[i, R + j] = Float64(gamma0) * w_eff / (max(rdeg[i], 1)^Float64(delta))
            M[R + j, i] = Float64(gamma0) * w_eff / (max(cdeg[j], 1)^Float64(delta))
        end
    end
    r_vec = alpha === nothing ? ones(Float64, S) : alpha
    return mutualistic_feasibility_cone(M; r = r_vec)
end

function mutualistic_feasibility_cone(x; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyBipartiteNetworksExt,
        :mutualistic_feasibility_cone, :BipartiteEcologicalNetworks
    )
    return ext._mutualistic_feasibility_cone_impl(x; kwargs...)
end

# ----------------------------------------------------------------------------
# 7. OpenTransferCospan (Cross-Taxon Proxy Transfer Cospan, EcologicalMetaAnalysis)
# ----------------------------------------------------------------------------

"""
    OpenTransferCospan <: AbstractOpenEcologicalSystem

Catlab-backed open cross-taxon proxy transfer cospan over [`EcologicalGraph`](@ref),
wrapping directional transfer bias bounds `[shift_lower, shift_upper]` and multiplicative
predictive variance inflation `variance_inflation` from source taxa (`dom`) to target taxa
(`codom`).

Sequential composition (`compose`) glues intermediate taxa along the boundary interface,
adds directional shift intervals by Minkowski addition `[sl₁ + sl₂, su₁ + su₂]`, and
multiplies variance inflation factors `v₁ * v₂`. Monoidal product (`otimes` / `⊗`) forms
parallel disjoint proxy transfer diagrams. Pairs directly with
`EcologicalMetaAnalysis.ProxyTransferModel` via [`meta_transfer_cospan`](@ref).
"""
struct OpenTransferCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    graph::EcologicalGraph{Symbol, Float64}
    node_names::Vector{Symbol}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    mu::Float64
    se::Float64
    tau2::Float64
    shift_lower::Float64
    shift_upper::Float64
    variance_inflation::Float64
    predictive_mean_lower::Float64
    predictive_mean_upper::Float64
    predictive_sd::Float64
    interval_lower::Float64
    interval_upper::Float64
    raw::Any
end

function _build_transfer_graph(
        node_names::Vector{Symbol},
        edges::Vector{Tuple{Int, Int, Symbol, Float64}}
    )
    g = EcologicalGraph{Symbol, Float64}()
    for nm in node_names
        add_part!(g, :Node; nname = nm)
    end
    for (u, v, en, w) in edges
        add_part!(g, :Edge; src = u, tgt = v, ename = en, weight = w)
    end
    return g
end

"""
    meta_transfer_cospan(source::Symbol, target::Symbol; mu=0.0, se=0.0, tau2=0.0,
                         shift_lower=0.0, shift_upper=0.0, variance_inflation=1.0,
                         crit=1.959963984540054, name=Symbol(source, :_to_, target),
                         raw=nothing) -> OpenTransferCospan
    meta_transfer_cospan(ptm; kwargs...) -> OpenTransferCospan

Construct an [`OpenTransferCospan`](@ref) representing cross-taxon/cross-system meta-analytic
proxy transfer from `source` to `target`, or lift an
`EcologicalMetaAnalysis.ProxyTransferModel` (requires `using EcologicalMetaAnalysis`).
"""
function meta_transfer_cospan(
        source::Symbol,
        target::Symbol;
        mu::Real = 0.0,
        se::Real = 0.0,
        tau2::Real = 0.0,
        shift_lower::Real = 0.0,
        shift_upper::Real = 0.0,
        variance_inflation::Real = 1.0,
        crit::Real = 1.959963984540054,
        name::Symbol = Symbol(source, :_to_, target),
        raw = nothing
    )
    muf = Float64(mu)
    sef = Float64(se)
    t2f = Float64(tau2)
    slf = Float64(shift_lower)
    suf = Float64(shift_upper)
    vif = Float64(variance_inflation)
    cf = Float64(crit)
    (isfinite(muf) && isfinite(sef) && isfinite(t2f) && isfinite(slf) && isfinite(suf) && isfinite(vif) && isfinite(cf)) ||
        throw(ArgumentError("transfer cospan parameters must be finite"))
    sef >= 0.0 || throw(ArgumentError("se must be non-negative, got $sef"))
    t2f >= 0.0 || throw(ArgumentError("tau2 must be non-negative, got $t2f"))
    slf <= suf || throw(ArgumentError("shift_lower ($slf) must be <= shift_upper ($suf)"))
    vif > 0.0 || throw(ArgumentError("variance_inflation must be positive, got $vif"))
    cf >= 0.0 || throw(ArgumentError("crit must be non-negative, got $cf"))

    pml = muf + slf
    pmu = muf + suf
    psd = sqrt(vif * (sef * sef + t2f))
    il = pml - cf * psd
    iu = pmu + cf * psd
    penalty = (suf - slf) + psd
    nodes = source === target ? Symbol[source] : Symbol[source, target]
    edges = source === target ?
        Tuple{Int, Int, Symbol, Float64}[(1, 1, name, penalty)] :
        Tuple{Int, Int, Symbol, Float64}[(1, 2, name, penalty)]
    g = _build_transfer_graph(nodes, edges)
    return OpenTransferCospan(
        name, g, nodes, Symbol[source], Symbol[target],
        muf, sef, t2f, slf, suf, vif, pml, pmu, psd, il, iu, raw
    )
end

function meta_transfer_cospan(ptm; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyMetaAnalysisExt,
        :meta_transfer_cospan, :EcologicalMetaAnalysis
    )
    return ext._meta_transfer_cospan_impl(ptm; kwargs...)
end

dom(c::OpenTransferCospan) = EcologyInterface(c.left_ports)
codom(c::OpenTransferCospan) = EcologyInterface(c.right_ports)
apex(c::OpenTransferCospan) = c.graph
feet(c::OpenTransferCospan) = (dom(c), codom(c))
ports(c::OpenTransferCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function legs(c::OpenTransferCospan)
    idx = Dict(nm => i for (i, nm) in enumerate(c.node_names))
    return (left = [idx[p] for p in c.left_ports], right = [idx[p] for p in c.right_ports])
end

function compose(a::OpenTransferCospan, b::OpenTransferCospan)
    length(a.right_ports) == length(b.left_ports) ||
        throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    idx_a = Dict(nm => i for (i, nm) in enumerate(a.node_names))
    idx_b = Dict(nm => i for (i, nm) in enumerate(b.node_names))
    pairs = Tuple{Int, Int}[
        (idx_a[a.right_ports[k]], idx_b[b.left_ports[k]])
            for k in eachindex(a.right_ports)
    ]
    new_nodes, map_a, map_b = _quotient_partition(a.node_names, b.node_names, pairs, Set{Symbol}())
    edges = Tuple{Int, Int, Symbol, Float64}[]
    for e in parts(a.graph, :Edge)
        push!(
            edges,
            (
                map_a[subpart(a.graph, e, :src)],
                map_a[subpart(a.graph, e, :tgt)],
                subpart(a.graph, e, :ename),
                subpart(a.graph, e, :weight),
            )
        )
    end
    for e in parts(b.graph, :Edge)
        push!(
            edges,
            (
                map_b[subpart(b.graph, e, :src)],
                map_b[subpart(b.graph, e, :tgt)],
                subpart(b.graph, e, :ename),
                subpart(b.graph, e, :weight),
            )
        )
    end
    g = _build_transfer_graph(new_nodes, edges)
    left_new = Symbol[new_nodes[map_a[idx_a[p]]] for p in a.left_ports]
    right_new = Symbol[new_nodes[map_b[idx_b[p]]] for p in b.right_ports]

    sl = a.shift_lower + b.shift_lower
    su = a.shift_upper + b.shift_upper
    vi = a.variance_inflation * b.variance_inflation
    t2 = a.tau2 + b.tau2
    pml = a.mu + sl
    pmu = a.mu + su
    psd = sqrt(vi * (a.se * a.se + t2))
    crit = 1.959963984540054
    il = min(a.interval_lower + b.shift_lower, pml - crit * psd)
    iu = max(a.interval_upper + b.shift_upper, pmu + crit * psd)
    return OpenTransferCospan(
        Symbol(a.name, :_, b.name), g, new_nodes, left_new, right_new,
        a.mu, a.se, t2, sl, su, vi, pml, pmu, psd, il, iu, nothing
    )
end

function otimes(a::OpenTransferCospan, b::OpenTransferCospan)
    taken = Set(a.node_names)
    b_nodes = Symbol[]
    b_map = Dict{Symbol, Symbol}()
    for nm in b.node_names
        cand = nm
        k = 2
        while cand in taken
            cand = Symbol(nm, :_, k)
            k += 1
        end
        push!(taken, cand)
        push!(b_nodes, cand)
        b_map[nm] = cand
    end
    new_nodes = vcat(a.node_names, b_nodes)
    na = length(a.node_names)
    edges = Tuple{Int, Int, Symbol, Float64}[]
    for e in parts(a.graph, :Edge)
        push!(
            edges,
            (
                subpart(a.graph, e, :src),
                subpart(a.graph, e, :tgt),
                subpart(a.graph, e, :ename),
                subpart(a.graph, e, :weight),
            )
        )
    end
    for e in parts(b.graph, :Edge)
        push!(
            edges,
            (
                na + subpart(b.graph, e, :src),
                na + subpart(b.graph, e, :tgt),
                subpart(b.graph, e, :ename),
                subpart(b.graph, e, :weight),
            )
        )
    end
    g = _build_transfer_graph(new_nodes, edges)
    left_new = vcat(a.left_ports, Symbol[b_map[p] for p in b.left_ports])
    right_new = vcat(a.right_ports, Symbol[b_map[p] for p in b.right_ports])
    sl = min(a.shift_lower, b.shift_lower)
    su = max(a.shift_upper, b.shift_upper)
    vi = max(a.variance_inflation, b.variance_inflation)
    mu_avg = 0.5 * (a.mu + b.mu)
    se_max = max(a.se, b.se)
    t2_max = max(a.tau2, b.tau2)
    psd = max(a.predictive_sd, b.predictive_sd)
    return OpenTransferCospan(
        Symbol(a.name, :_x_, b.name), g, new_nodes, left_new, right_new,
        mu_avg, se_max, t2_max, sl, su, vi,
        min(a.predictive_mean_lower, b.predictive_mean_lower),
        max(a.predictive_mean_upper, b.predictive_mean_upper),
        psd,
        min(a.interval_lower, b.interval_lower),
        max(a.interval_upper, b.interval_upper),
        nothing
    )
end
