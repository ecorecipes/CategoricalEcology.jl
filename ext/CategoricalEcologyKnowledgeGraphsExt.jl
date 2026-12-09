module CategoricalEcologyKnowledgeGraphsExt

using CategoricalEcology
using CategoricalEcology: EcologicalGraph, OpenKnowledgeGraphCospan,
    ProvenanceGradeLattice, as_lawvere_category, open_knowledge_graph_cospan
using ACSets: add_part!, nparts, parts, subpart
import EcologicalKnowledgeGraphs as EKG

# ----------------------------------------------------------------------------
# Internal helpers (public EcologicalKnowledgeGraphs API only; zero overwrites)
# ----------------------------------------------------------------------------

function _normalize_symbol_filter(spec)::Union{Nothing, Set{Symbol}}
    spec === nothing && return nothing
    if spec isa Symbol
        return Set{Symbol}(Symbol[spec])
    elseif spec isa AbstractString
        return Set{Symbol}(Symbol[Symbol(spec)])
    else
        out = Set{Symbol}()
        for item in spec
            push!(out, Symbol(item))
        end
        return out
    end
end

function _edge_numeric_weight(
        edge::EKG.EcoEdge,
        weight_property::Symbol,
        default_weight::Float64
    )::Float64
    if haskey(edge.properties, weight_property)
        raw = edge.properties[weight_property]
        if raw isa Real && !(raw isa Bool)
            wf = Float64(raw)
            isfinite(wf) || throw(
                ArgumentError(
                    "edge weight property :$weight_property on (:$(edge.subject), :$(edge.relation), :$(edge.object)) must be finite, got $raw"
                )
            )
            return wf
        end
    end
    return default_weight
end

function _extract_kg_components(
        g::EKG.EcoKnowledgeGraph;
        relations = nothing,
        kinds = nothing,
        include_isolated::Bool = true,
        weight_property::Symbol = :weight,
        default_weight::Real = 1.0
    )
    dw = Float64(default_weight)
    isfinite(dw) || throw(ArgumentError("default_weight must be finite, got $default_weight"))
    rel_filter = _normalize_symbol_filter(relations)
    kind_filter = _normalize_symbol_filter(kinds)

    candidate_nodes = Set{Symbol}()
    all_ents = EKG.entities(g)
    for ent in all_ents
        kind_filter !== nothing && !(ent.kind in kind_filter) && continue
        push!(candidate_nodes, ent.id)
    end

    kept_edges = EKG.EcoEdge[]
    incident_nodes = Set{Symbol}()
    for e in EKG.relations(g)
        rel_filter !== nothing && !(e.relation in rel_filter) && continue
        if (e.subject in candidate_nodes) && (e.object in candidate_nodes)
            push!(kept_edges, e)
            push!(incident_nodes, e.subject)
            push!(incident_nodes, e.object)
        end
    end

    final_set = if include_isolated || rel_filter === nothing
        candidate_nodes
    else
        incident_nodes
    end

    node_names = Symbol[]
    node_labels = Dict{Symbol, String}()
    node_kinds = Dict{Symbol, Symbol}()
    idx_map = Dict{Symbol, Int}()
    eco_graph = EcologicalGraph{Symbol, Float64}()

    for ent in all_ents
        ent.id in final_set || continue
        push!(node_names, ent.id)
        node_labels[ent.id] = ent.label
        node_kinds[ent.id] = ent.kind
        idx_map[ent.id] = add_part!(eco_graph, :Node; nname = ent.id)
    end

    for e in kept_edges
        u = idx_map[e.subject]
        v = idx_map[e.object]
        w = _edge_numeric_weight(e, weight_property, dw)
        add_part!(eco_graph, :Edge; src = u, tgt = v, ename = e.relation, weight = w)
    end

    return eco_graph, node_names, node_labels, node_kinds
end

function _default_boundary_ports(
        g::EcologicalGraph{Symbol, Float64},
        node_names::Vector{Symbol}
    )::Tuple{Vector{Symbol}, Vector{Symbol}}
    n = length(node_names)
    in_deg = zeros(Int, n)
    out_deg = zeros(Int, n)
    for e in parts(g, :Edge)
        out_deg[subpart(g, e, :src)] += 1
        in_deg[subpart(g, e, :tgt)] += 1
    end
    left_ports = Symbol[]
    right_ports = Symbol[]
    for i in 1:n
        if in_deg[i] == 0 && out_deg[i] > 0
            push!(left_ports, node_names[i])
        end
        if out_deg[i] == 0 && in_deg[i] > 0
            push!(right_ports, node_names[i])
        end
    end
    return left_ports, right_ports
end

function _bbnet_relation_symbol(w::Int)::Symbol
    w > 0 && return :facilitates
    w < 0 && return :suppresses
    return :neutral
end

function _extract_bbnet_components(
        m::EKG.BBNetModel;
        include_neutral::Bool = false
    )
    n = length(m.node_ids)
    eco_graph = EcologicalGraph{Symbol, Float64}()
    node_names = Symbol[id for id in m.node_ids]
    node_labels = Dict{Symbol, String}()
    node_kinds = Dict{Symbol, Symbol}()

    for i in 1:n
        id = m.node_ids[i]
        add_part!(eco_graph, :Node; nname = id)
        node_labels[id] = m.node_labels[i]
        node_kinds[id] = m.node_kinds[i]
    end

    for i in 1:n, j in 1:n
        w = m.interaction_matrix[i, j]
        w === nothing && continue
        (w == 0 && !include_neutral) && continue
        rel = _bbnet_relation_symbol(w)
        add_part!(eco_graph, :Edge; src = i, tgt = j, ename = rel, weight = Float64(w))
    end

    return eco_graph, node_names, node_labels, node_kinds
end

# ----------------------------------------------------------------------------
# 1. to_ecological_graph (EcoKnowledgeGraph & BBNetModel -> EcologicalGraph)
# ----------------------------------------------------------------------------

function _to_ecological_graph_impl(
        g::EKG.EcoKnowledgeGraph;
        relations = nothing,
        kinds = nothing,
        include_isolated::Bool = true,
        weight_property::Symbol = :weight,
        default_weight::Real = 1.0
    )::EcologicalGraph{Symbol, Float64}
    eco_graph, _, _, _ = _extract_kg_components(
        g;
        relations = relations,
        kinds = kinds,
        include_isolated = include_isolated,
        weight_property = weight_property,
        default_weight = default_weight
    )
    return eco_graph
end

function _to_ecological_graph_impl(
        m::EKG.BBNetModel;
        include_neutral::Bool = false
    )::EcologicalGraph{Symbol, Float64}
    eco_graph, _, _, _ = _extract_bbnet_components(m; include_neutral = include_neutral)
    return eco_graph
end

function _to_ecological_graph_impl(x; kwargs...)
    throw(
        ArgumentError(
            "to_ecological_graph expects an EcologicalKnowledgeGraphs.EcoKnowledgeGraph " *
                "or BBNetModel, got $(typeof(x))"
        )
    )
end

# ----------------------------------------------------------------------------
# 2. to_open_ecological_graph (EcoKnowledgeGraph & BBNetModel -> OpenKnowledgeGraphCospan)
# ----------------------------------------------------------------------------

function _to_open_ecological_graph_impl(
        g::EKG.EcoKnowledgeGraph;
        relations = nothing,
        kinds = nothing,
        include_isolated::Bool = true,
        left::Union{Nothing, AbstractVector{Symbol}} = nothing,
        right::Union{Nothing, AbstractVector{Symbol}} = nothing,
        weight_property::Symbol = :weight,
        default_weight::Real = 1.0,
        name::Symbol = g.name
    )::OpenKnowledgeGraphCospan
    eco_graph, node_names, node_labels, node_kinds = _extract_kg_components(
        g;
        relations = relations,
        kinds = kinds,
        include_isolated = include_isolated,
        weight_property = weight_property,
        default_weight = default_weight
    )
    def_left, def_right = _default_boundary_ports(eco_graph, node_names)
    l_ports = left === nothing ? def_left : collect(Symbol, left)
    r_ports = right === nothing ? def_right : collect(Symbol, right)
    return open_knowledge_graph_cospan(
        eco_graph, l_ports, r_ports;
        name = name,
        node_labels = node_labels,
        node_kinds = node_kinds,
        evidence_ledger = g.evidence_ledger,
        commitment_ledger = g.commitment_ledger,
        raw = g
    )
end

function _to_open_ecological_graph_impl(
        m::EKG.BBNetModel;
        left::Union{Nothing, AbstractVector{Symbol}} = nothing,
        right::Union{Nothing, AbstractVector{Symbol}} = nothing,
        include_neutral::Bool = false,
        name::Symbol = m.name
    )::OpenKnowledgeGraphCospan
    eco_graph, node_names, node_labels, node_kinds = _extract_bbnet_components(
        m; include_neutral = include_neutral
    )
    def_left, def_right = _default_boundary_ports(eco_graph, node_names)
    l_ports = left === nothing ? def_left : collect(Symbol, left)
    r_ports = right === nothing ? def_right : collect(Symbol, right)
    return open_knowledge_graph_cospan(
        eco_graph, l_ports, r_ports;
        name = name,
        node_labels = node_labels,
        node_kinds = node_kinds,
        evidence_ledger = nothing,
        commitment_ledger = nothing,
        raw = m
    )
end

function _to_open_ecological_graph_impl(x; kwargs...)
    throw(
        ArgumentError(
            "to_open_ecological_graph expects an EcologicalKnowledgeGraphs.EcoKnowledgeGraph " *
                "or BBNetModel, got $(typeof(x))"
        )
    )
end

# ----------------------------------------------------------------------------
# 3. Lawvere category lift for EcoKnowledgeGraph & BBNetModel
# ----------------------------------------------------------------------------

function _handles_lawvere(x)::Bool
    return (x isa EKG.EcoKnowledgeGraph) || (x isa EKG.BBNetModel)
end

function _as_lawvere_impl(
        g::EKG.EcoKnowledgeGraph;
        relations = nothing,
        kinds = nothing,
        include_isolated::Bool = true,
        weight_property::Symbol = :weight,
        default_weight::Real = 1.0,
        edge_cost::Symbol = :unit,
        name::Symbol = g.name
    )
    c = _to_open_ecological_graph_impl(
        g;
        relations = relations,
        kinds = kinds,
        include_isolated = include_isolated,
        weight_property = weight_property,
        default_weight = default_weight,
        name = name
    )
    return as_lawvere_category(c; name = name, edge_cost = edge_cost)
end

function _as_lawvere_impl(
        m::EKG.BBNetModel;
        include_neutral::Bool = false,
        edge_cost::Symbol = :unit,
        name::Symbol = m.name
    )
    c = _to_open_ecological_graph_impl(m; include_neutral = include_neutral, name = name)
    return as_lawvere_category(c; name = name, edge_cost = edge_cost)
end

# ----------------------------------------------------------------------------
# 4. Direct ProvenanceGradeLattice lift from EcoKnowledgeGraph's EvidenceLedger
# ----------------------------------------------------------------------------

function CategoricalEcology.ProvenanceGradeLattice(
        g::EKG.EcoKnowledgeGraph;
        name::Symbol = g.name
    )
    ev = g.evidence_ledger
    ev === nothing && return ProvenanceGradeLattice(Symbol[]; name = name)
    grades = Symbol[p.grade for p in ev.parameters]
    pnames = Symbol[p.name for p in ev.parameters]
    return ProvenanceGradeLattice(grades; parameter_names = pnames, name = name)
end

end # module CategoricalEcologyKnowledgeGraphsExt
