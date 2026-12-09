#=
Native Catlab/ACSets open ecological knowledge graph cospans (`OpenKnowledgeGraphCospan`)
backed by `SchEcologicalGraph` / `EcologicalGraph`, preserving entity labels, entity kinds,
directed relation types, signed or unsigned edge weights, and attached `ModelProvenance`
evidence/commitment metadata across `compose`, `otimes`, and Catlab `@relation` `oapply`.

Domain-specific lifters for `EcologicalKnowledgeGraphs.jl` (`EcoKnowledgeGraph` and
`BBNetModel`) live in the zero-overwrite weak-dependency extension #23
`ext/CategoricalEcologyKnowledgeGraphsExt.jl`.
=#

# ----------------------------------------------------------------------------
# Provenance metadata merging helper (type-agnostic; no hard ModelProvenance dep)
# ----------------------------------------------------------------------------

function _collect_provenance_items!(out::Vector{Any}, x)
    x === nothing && return out
    if x isa Tuple
        for item in x
            _collect_provenance_items!(out, item)
        end
    else
        already = false
        for prev in out
            if prev === x
                already = true
                break
            end
        end
        already || push!(out, x)
    end
    return out
end

function _merge_provenance_meta(items...)
    collected = Any[]
    for item in items
        _collect_provenance_items!(collected, item)
    end
    n = length(collected)
    n == 0 && return nothing
    n == 1 && return collected[1]
    return Tuple(collected)
end

# ----------------------------------------------------------------------------
# OpenKnowledgeGraphCospan <: AbstractOpenEcologicalSystem
# ----------------------------------------------------------------------------

"""
    OpenKnowledgeGraphCospan <: AbstractOpenEcologicalSystem

Catlab-backed structured/decorated cospan over a labelled, typed ecological knowledge graph
backed by [`EcologicalGraph`](@ref) (`SchEcologicalGraph`):
- `name`: identifier
- `graph`: Catlab [`EcologicalGraph`](@ref)`{Symbol, Float64}` apex where `nname` stores
  entity IDs, `ename` stores relation types, and `weight` stores finite (possibly signed)
  edge weights
- `node_names`: ordered entity IDs matching `parts(graph, :Node)`
- `node_labels`: human-readable entity display labels (`Dict{Symbol, String}`)
- `node_kinds`: entity kind annotations (`Dict{Symbol, Symbol}`)
- `edge_relations`: ordered relation types matching `parts(graph, :Edge)`
- `left_ports`, `right_ports`: ordered domain and codomain boundary entity IDs
- `evidence_ledger`: attached `ModelProvenance.EvidenceLedger` (or `nothing`, or a flat
  `Tuple` of distinct ledgers after composition)
- `commitment_ledger`: attached `ModelProvenance.CommitmentLedger` (or `nothing`, or a flat
  `Tuple` of distinct ledgers after composition)
- `raw`: optional originating object (e.g. `EcologicalKnowledgeGraphs.EcoKnowledgeGraph` or
  `EcologicalKnowledgeGraphs.BBNetModel`)

Supports `compose` (also via qualified `Catlab.Theories.⋅`), `otimes` (`⊗`), `oapply`,
`dom`, `codom`, `apex`, `legs`, `feet`, `ports`, and [`as_lawvere_category`](@ref).
"""
struct OpenKnowledgeGraphCospan <: AbstractOpenEcologicalSystem
    name::Symbol
    graph::EcologicalGraph{Symbol, Float64}
    node_names::Vector{Symbol}
    node_labels::Dict{Symbol, String}
    node_kinds::Dict{Symbol, Symbol}
    edge_relations::Vector{Symbol}
    left_ports::Vector{Symbol}
    right_ports::Vector{Symbol}
    evidence_ledger::Any
    commitment_ledger::Any
    raw::Any
end

function _copy_eco_graph_kg(
        g::EcologicalGraph
    )::Tuple{EcologicalGraph{Symbol, Float64}, Vector{Symbol}, Vector{Symbol}}
    nn = nparts(g, :Node)
    ne = nparts(g, :Edge)
    nnames = Vector{Symbol}(undef, nn)
    for i in 1:nn
        nnames[i] = Symbol(subpart(g, i, :nname))
    end
    allunique(nnames) ||
        throw(ArgumentError("EcologicalGraph node names must be unique, got $nnames"))
    erels = Vector{Symbol}(undef, ne)
    out = EcologicalGraph{Symbol, Float64}()
    for nm in nnames
        add_part!(out, :Node; nname = nm)
    end
    for e in 1:ne
        u = subpart(g, e, :src)
        v = subpart(g, e, :tgt)
        rel = Symbol(subpart(g, e, :ename))
        w_raw = subpart(g, e, :weight)
        w_raw isa Real ||
            throw(ArgumentError("EcologicalGraph edge $e weight must be a real number, got $w_raw"))
        w = Float64(w_raw)
        isfinite(w) ||
            throw(ArgumentError("EcologicalGraph edge $e weight must be finite, got $w"))
        add_part!(out, :Edge; src = u, tgt = v, ename = rel, weight = w)
        erels[e] = rel
    end
    return out, nnames, erels
end

function _resolve_kg_ports(
        node_names::Vector{Symbol},
        port_spec::AbstractVector{Symbol},
        side::Symbol
    )::Vector{Symbol}
    known = Set{Symbol}(node_names)
    out = Vector{Symbol}(undef, length(port_spec))
    for (k, p) in enumerate(port_spec)
        p in known || throw(
            CospanInterfaceError(
                :open_knowledge_graph_cospan,
                "$side port :$p not in EcologicalGraph node names"
            )
        )
        out[k] = p
    end
    return out
end

function _normalize_kg_labels(
        node_names::Vector{Symbol},
        labels::AbstractDict{Symbol, <:AbstractString}
    )::Dict{Symbol, String}
    out = Dict{Symbol, String}()
    for nm in node_names
        out[nm] = haskey(labels, nm) ? String(labels[nm]) : String(nm)
    end
    return out
end

function _normalize_kg_kinds(
        node_names::Vector{Symbol},
        kinds::AbstractDict{Symbol, Symbol}
    )::Dict{Symbol, Symbol}
    out = Dict{Symbol, Symbol}()
    for nm in node_names
        out[nm] = get(kinds, nm, :Entity)
    end
    return out
end

"""
    open_knowledge_graph_cospan(graph::EcologicalGraph, left=Symbol[], right=Symbol[];
                                name=:knowledge_graph, node_labels=Dict(), node_kinds=Dict(),
                                evidence_ledger=nothing, commitment_ledger=nothing,
                                raw=nothing) -> OpenKnowledgeGraphCospan
    open_knowledge_graph_cospan(name::Symbol, node_names, edges;
                                left=Symbol[], right=Symbol[], node_labels=Dict(),
                                node_kinds=Dict(), evidence_ledger=nothing,
                                commitment_ledger=nothing, raw=nothing) -> OpenKnowledgeGraphCospan
    open_knowledge_graph_cospan(x; kwargs...) -> OpenKnowledgeGraphCospan

Construct an [`OpenKnowledgeGraphCospan`](@ref) directly from a Catlab
[`EcologicalGraph`](@ref) ACSet or from `node_names` and `(src, relation, tgt, weight)`
edge tuples, or lift an `EcologicalKnowledgeGraphs.EcoKnowledgeGraph` or
`EcologicalKnowledgeGraphs.BBNetModel` (requires `using EcologicalKnowledgeGraphs`).
"""
function open_knowledge_graph_cospan(
        graph::EcologicalGraph,
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[];
        name::Symbol = :knowledge_graph,
        node_labels::AbstractDict{Symbol, <:AbstractString} = Dict{Symbol, String}(),
        node_kinds::AbstractDict{Symbol, Symbol} = Dict{Symbol, Symbol}(),
        evidence_ledger = nothing,
        commitment_ledger = nothing,
        raw = nothing
    )::OpenKnowledgeGraphCospan
    g_copy, nnames, erels = _copy_eco_graph_kg(graph)
    l_ports = _resolve_kg_ports(nnames, left, :left)
    r_ports = _resolve_kg_ports(nnames, right, :right)
    lbls = _normalize_kg_labels(nnames, node_labels)
    knds = _normalize_kg_kinds(nnames, node_kinds)
    return OpenKnowledgeGraphCospan(
        name, g_copy, nnames, lbls, knds, erels, l_ports, r_ports,
        evidence_ledger, commitment_ledger, raw
    )
end

function open_knowledge_graph_cospan(
        name::Symbol,
        node_names::AbstractVector{Symbol},
        edges::AbstractVector{<:Tuple{Symbol, Symbol, Symbol, Real}} = Tuple{
            Symbol, Symbol, Symbol, Float64,
        }[];
        left::AbstractVector{Symbol} = Symbol[],
        right::AbstractVector{Symbol} = Symbol[],
        node_labels::AbstractDict{Symbol, <:AbstractString} = Dict{Symbol, String}(),
        node_kinds::AbstractDict{Symbol, Symbol} = Dict{Symbol, Symbol}(),
        evidence_ledger = nothing,
        commitment_ledger = nothing,
        raw = nothing
    )::OpenKnowledgeGraphCospan
    ns = collect(Symbol, node_names)
    allunique(ns) || throw(ArgumentError("node_names must be unique, got $ns"))
    idx = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(ns))
    g = EcologicalGraph{Symbol, Float64}()
    for nm in ns
        add_part!(g, :Node; nname = nm)
    end
    for (u, rel, v, w) in edges
        haskey(idx, u) || throw(ArgumentError("edge source :$u not in node_names"))
        haskey(idx, v) || throw(ArgumentError("edge target :$v not in node_names"))
        wf = Float64(w)
        isfinite(wf) || throw(ArgumentError("edge weight for ($u, $rel, $v) must be finite, got $w"))
        add_part!(g, :Edge; src = idx[u], tgt = idx[v], ename = rel, weight = wf)
    end
    return open_knowledge_graph_cospan(
        g, left, right;
        name = name,
        node_labels = node_labels,
        node_kinds = node_kinds,
        evidence_ledger = evidence_ledger,
        commitment_ledger = commitment_ledger,
        raw = raw
    )
end

function open_knowledge_graph_cospan(x; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyKnowledgeGraphsExt,
        :open_knowledge_graph_cospan, :EcologicalKnowledgeGraphs
    )
    return ext._to_open_ecological_graph_impl(x; kwargs...)
end

dom(c::OpenKnowledgeGraphCospan) = EcologyInterface(c.left_ports)
codom(c::OpenKnowledgeGraphCospan) = EcologyInterface(c.right_ports)
apex(c::OpenKnowledgeGraphCospan) = c.graph
feet(c::OpenKnowledgeGraphCospan) = (dom(c), codom(c))
ports(c::OpenKnowledgeGraphCospan) = (left = copy(c.left_ports), right = copy(c.right_ports))

function legs(c::OpenKnowledgeGraphCospan)
    idx = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(c.node_names))
    return (
        left = Int[idx[p] for p in c.left_ports],
        right = Int[idx[p] for p in c.right_ports],
    )
end

function compose(a::OpenKnowledgeGraphCospan, b::OpenKnowledgeGraphCospan)
    length(a.right_ports) == length(b.left_ports) || throw(
        CospanInterfaceError(
            :compose,
            "|codom(a)|=$(length(a.right_ports)) != |dom(b)|=$(length(b.left_ports))"
        )
    )
    idx_a = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(a.node_names))
    idx_b = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(b.node_names))
    pairs = Tuple{Int, Int}[
        (idx_a[a.right_ports[k]], idx_b[b.left_ports[k]])
            for k in eachindex(a.right_ports)
    ]
    new_nodes, map_a, map_b = _quotient_partition(
        a.node_names, b.node_names, pairs, Set{Symbol}()
    )
    g = EcologicalGraph{Symbol, Float64}()
    for nm in new_nodes
        add_part!(g, :Node; nname = nm)
    end
    erels = Symbol[]
    for e in parts(a.graph, :Edge)
        rel = subpart(a.graph, e, :ename)
        add_part!(
            g, :Edge;
            src = map_a[subpart(a.graph, e, :src)],
            tgt = map_a[subpart(a.graph, e, :tgt)],
            ename = rel,
            weight = subpart(a.graph, e, :weight)
        )
        push!(erels, rel)
    end
    for e in parts(b.graph, :Edge)
        rel = subpart(b.graph, e, :ename)
        add_part!(
            g, :Edge;
            src = map_b[subpart(b.graph, e, :src)],
            tgt = map_b[subpart(b.graph, e, :tgt)],
            ename = rel,
            weight = subpart(b.graph, e, :weight)
        )
        push!(erels, rel)
    end
    lbls = Dict{Symbol, String}()
    knds = Dict{Symbol, Symbol}()
    for (j, nm) in enumerate(b.node_names)
        dest = new_nodes[map_b[j]]
        lbls[dest] = get(b.node_labels, nm, String(nm))
        knds[dest] = get(b.node_kinds, nm, :Entity)
    end
    for (i, nm) in enumerate(a.node_names)
        dest = new_nodes[map_a[i]]
        lbls[dest] = get(a.node_labels, nm, String(nm))
        knds[dest] = get(a.node_kinds, nm, :Entity)
    end
    left_new = Symbol[new_nodes[map_a[idx_a[p]]] for p in a.left_ports]
    right_new = Symbol[new_nodes[map_b[idx_b[p]]] for p in b.right_ports]
    ev = _merge_provenance_meta(a.evidence_ledger, b.evidence_ledger)
    cm = _merge_provenance_meta(a.commitment_ledger, b.commitment_ledger)
    return OpenKnowledgeGraphCospan(
        Symbol(a.name, :_, b.name), g, new_nodes, lbls, knds, erels,
        left_new, right_new, ev, cm, nothing
    )
end

function otimes(a::OpenKnowledgeGraphCospan, b::OpenKnowledgeGraphCospan)
    na = length(a.node_names)
    nb = length(b.node_names)
    taken = Set{Symbol}(a.node_names)
    b_nodes = Vector{Symbol}(undef, nb)
    b_map = Dict{Symbol, Symbol}()
    for (j, nm) in enumerate(b.node_names)
        cand = _disambiguate_name(nm, taken)
        b_nodes[j] = cand
        b_map[nm] = cand
    end
    new_nodes = vcat(a.node_names, b_nodes)
    g = EcologicalGraph{Symbol, Float64}()
    for nm in new_nodes
        add_part!(g, :Node; nname = nm)
    end
    erels = Symbol[]
    for e in parts(a.graph, :Edge)
        rel = subpart(a.graph, e, :ename)
        add_part!(
            g, :Edge;
            src = subpart(a.graph, e, :src),
            tgt = subpart(a.graph, e, :tgt),
            ename = rel,
            weight = subpart(a.graph, e, :weight)
        )
        push!(erels, rel)
    end
    for e in parts(b.graph, :Edge)
        rel = subpart(b.graph, e, :ename)
        add_part!(
            g, :Edge;
            src = na + subpart(b.graph, e, :src),
            tgt = na + subpart(b.graph, e, :tgt),
            ename = rel,
            weight = subpart(b.graph, e, :weight)
        )
        push!(erels, rel)
    end
    lbls = Dict{Symbol, String}()
    knds = Dict{Symbol, Symbol}()
    for nm in a.node_names
        lbls[nm] = get(a.node_labels, nm, String(nm))
        knds[nm] = get(a.node_kinds, nm, :Entity)
    end
    for (j, nm) in enumerate(b.node_names)
        dest = b_nodes[j]
        lbls[dest] = get(b.node_labels, nm, String(nm))
        knds[dest] = get(b.node_kinds, nm, :Entity)
    end
    left_new = vcat(a.left_ports, Symbol[b_map[p] for p in b.left_ports])
    right_new = vcat(a.right_ports, Symbol[b_map[p] for p in b.right_ports])
    ev = _merge_provenance_meta(a.evidence_ledger, b.evidence_ledger)
    cm = _merge_provenance_meta(a.commitment_ledger, b.commitment_ledger)
    return OpenKnowledgeGraphCospan(
        Symbol(a.name, :_x_, b.name), g, new_nodes, lbls, knds, erels,
        left_new, right_new, ev, cm, nothing
    )
end

"""
    oapply(uwd::UndirectedWiringDiagram,
           cospans::AbstractDict{Symbol, <:OpenKnowledgeGraphCospan}) -> OpenKnowledgeGraphCospan

Compose open ecological knowledge graph cospans along a Catlab `UndirectedWiringDiagram`
(`@relation`), gluing all boundary entity ports wired to the same junction while preserving
entity labels, kinds, directed relation types, edge weights, and attached `ModelProvenance`
ledgers.
"""
function oapply(
        uwd::UndirectedWiringDiagram,
        cospans::AbstractDict{Symbol, <:OpenKnowledgeGraphCospan}
    )::OpenKnowledgeGraphCospan
    b_ids = Int[b for b in boxes(uwd)]
    isempty(b_ids) &&
        throw(CospanInterfaceError(:oapply, "UndirectedWiringDiagram has no boxes"))
    box_cospans = OpenKnowledgeGraphCospan[]
    offsets = Int[]
    total_nodes = 0
    for b in b_ids
        bname = subpart(uwd, b, :name)
        haskey(cospans, bname) || throw(
            CospanInterfaceError(
                :oapply,
                "missing OpenKnowledgeGraphCospan for box :$bname"
            )
        )
        c = cospans[bname]
        push!(box_cospans, c)
        push!(offsets, total_nodes)
        total_nodes += length(c.node_names)
    end

    parent = collect(1:total_nodes)
    junction_rep = Dict{Int, Int}()
    for (bi, b) in enumerate(b_ids)
        c = box_cospans[bi]
        p_all = vcat(c.left_ports, c.right_ports)
        idx_c = Dict{Symbol, Int}(nm => i for (i, nm) in enumerate(c.node_names))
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
            node_global = offsets[bi] + idx_c[p_all[k]]
            if haskey(junction_rep, j)
                r1 = _uf_find!(parent, junction_rep[j])
                r2 = _uf_find!(parent, node_global)
                r1 != r2 && (parent[r2] = r1)
            else
                junction_rep[j] = node_global
            end
        end
    end

    root_to_new = Dict{Int, Int}()
    new_nodes = Symbol[]
    taken = Set{Symbol}()
    lbls = Dict{Symbol, String}()
    knds = Dict{Symbol, Symbol}()
    for (bi, c) in enumerate(box_cospans)
        for (i, nm) in enumerate(c.node_names)
            r = _uf_find!(parent, offsets[bi] + i)
            if !haskey(root_to_new, r)
                cand = _disambiguate_name(nm, taken)
                push!(new_nodes, cand)
                root_to_new[r] = length(new_nodes)
                lbls[cand] = get(c.node_labels, nm, String(nm))
                knds[cand] = get(c.node_kinds, nm, :Entity)
            end
        end
    end

    g = EcologicalGraph{Symbol, Float64}()
    for nm in new_nodes
        add_part!(g, :Node; nname = nm)
    end
    erels = Symbol[]
    for (bi, c) in enumerate(box_cospans)
        off = offsets[bi]
        for e in parts(c.graph, :Edge)
            u = root_to_new[_uf_find!(parent, off + subpart(c.graph, e, :src))]
            v = root_to_new[_uf_find!(parent, off + subpart(c.graph, e, :tgt))]
            rel = subpart(c.graph, e, :ename)
            add_part!(
                g, :Edge;
                src = u, tgt = v, ename = rel,
                weight = subpart(c.graph, e, :weight)
            )
            push!(erels, rel)
        end
    end

    outer_ports = Symbol[]
    for op in ports(uwd; outer = true)
        j = junction(uwd, op; outer = true)
        haskey(junction_rep, j) &&
            push!(outer_ports, new_nodes[root_to_new[_uf_find!(parent, junction_rep[j])]])
    end

    ev_items = Any[]
    cm_items = Any[]
    for c in box_cospans
        _collect_provenance_items!(ev_items, c.evidence_ledger)
        _collect_provenance_items!(cm_items, c.commitment_ledger)
    end
    ev = isempty(ev_items) ? nothing : (length(ev_items) == 1 ? ev_items[1] : Tuple(ev_items))
    cm = isempty(cm_items) ? nothing : (length(cm_items) == 1 ? cm_items[1] : Tuple(cm_items))
    return OpenKnowledgeGraphCospan(
        :uwd_knowledge_graph_composite, g, new_nodes, lbls, knds, erels,
        outer_ports, Symbol[], ev, cm, nothing
    )
end

# ----------------------------------------------------------------------------
# Weak-dependency extension entry points for EcologicalKnowledgeGraphs.jl (#23)
# ----------------------------------------------------------------------------

"""
    to_ecological_graph(x; kwargs...) -> EcologicalGraph{Symbol, Float64}

Lift an `EcologicalKnowledgeGraphs.EcoKnowledgeGraph` or
`EcologicalKnowledgeGraphs.BBNetModel` into a native Catlab [`EcologicalGraph`](@ref) ACSet
over [`SchEcologicalGraph`](@ref) (requires `using EcologicalKnowledgeGraphs`).

For `EcoKnowledgeGraph`:
- `relations = nothing`: optional `Symbol` or collection of relation `Symbol`s to retain.
- `kinds = nothing`: optional `Symbol` or collection of entity kind `Symbol`s to retain.
- `include_isolated = true`: when `false` and `relations` is specified, drop nodes not
  incident to any retained edge.
- `weight_property = :weight`, `default_weight = 1.0`: numeric edge property mapped to
  `EcologicalGraph` `weight`.

For `BBNetModel`:
- `include_neutral = false`: include `0`-weight edges when `true`.
- Retains exact signed interaction weights in `-4.0..+4.0` on `weight` and maps edge
  polarity to `:facilitates` (`w > 0`), `:suppresses` (`w < 0`), or `:neutral` (`w == 0`).
"""
function to_ecological_graph(x; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyKnowledgeGraphsExt,
        :to_ecological_graph, :EcologicalKnowledgeGraphs
    )
    return ext._to_ecological_graph_impl(x; kwargs...)
end

"""
    to_open_ecological_graph(x; kwargs...) -> OpenKnowledgeGraphCospan

Lift an `EcologicalKnowledgeGraphs.EcoKnowledgeGraph` or
`EcologicalKnowledgeGraphs.BBNetModel` into a composable [`OpenKnowledgeGraphCospan`](@ref)
backed by [`EcologicalGraph`](@ref), preserving entity labels, entity kinds, directed
relation types, edge weights, and attached `ModelProvenance` `evidence_ledger` /
`commitment_ledger` metadata (requires `using EcologicalKnowledgeGraphs`).

Supports the same filtering keywords as [`to_ecological_graph`](@ref) plus `left`, `right`,
and `name`. When `left` or `right` is `nothing`, defaults to graph source nodes
(`in-degree == 0, out-degree > 0`) and sink nodes (`out-degree == 0, in-degree > 0`),
respectively.
"""
function to_open_ecological_graph(x; kwargs...)
    ext = _require_ext(
        :CategoricalEcologyKnowledgeGraphsExt,
        :to_open_ecological_graph, :EcologicalKnowledgeGraphs
    )
    return ext._to_open_ecological_graph_impl(x; kwargs...)
end
