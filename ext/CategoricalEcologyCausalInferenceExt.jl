module CategoricalEcologyCausalInferenceExt

using CategoricalEcology
using CategoricalEcology: LawvereCategory, MarkovInterventionDiagram,
    TransportabilityMorphism, tropical_closure,
    _build_causal_eco_graph, _normalize_symbol_list
import EcologicalCausalInference as ECI

function _markov_intervention_diagram_impl(
        g::ECI.AbstractCausalGraph,
        treatment;
        name::Symbol = :markov_intervention
    )
    admg = ECI.ADMG(g)
    tx = _normalize_symbol_list(treatment)
    m_admg = ECI.mutilate(admg, tx; incoming = true, outgoing = false)
    sw = ECI.swig(admg, tx)
    eco_g = _build_causal_eco_graph(admg.vertices, m_admg.directed)
    return MarkovInterventionDiagram(
        name,
        copy(admg.vertices),
        copy(admg.directed),
        copy(admg.bidirected),
        tx,
        copy(m_admg.directed),
        copy(m_admg.bidirected),
        copy(sw.graph.vertices),
        copy(sw.graph.directed),
        copy(sw.graph.bidirected),
        copy(sw.fixed_nodes),
        eco_g,
        g,
        sw
    )
end

function _shifted_mechanisms(sd::ECI.SelectionDiagram)::Vector{Symbol}
    sset = Set{Symbol}(sd.selection_nodes)
    shifted = Symbol[]
    seen = Set{Symbol}()
    for (u, v) in sd.graph.directed
        if (u in sset) && !(v in seen)
            push!(seen, v)
            push!(shifted, v)
        end
    end
    return shifted
end

function _transportability_morphism_impl(
        sd::ECI.SelectionDiagram,
        treatment,
        outcome;
        target_covariates::Union{Nothing, AbstractVector{Symbol}} = nothing,
        source_name::Symbol = :source_ecosystem,
        target_name::Symbol = :target_ecosystem
    )
    tx = _normalize_symbol_list(treatment)
    out = _normalize_symbol_list(outcome)
    tr = ECI.check_transportability(sd, tx, out; target_covariates = target_covariates)
    shifted = _shifted_mechanisms(sd)
    eco_g = _build_causal_eco_graph(sd.graph.vertices, sd.graph.directed)
    return TransportabilityMorphism(
        source_name,
        target_name,
        tx,
        out,
        copy(sd.selection_nodes),
        shifted,
        tr.transportable,
        tr.mode,
        copy(tr.reweight_set),
        copy(tr.blocking_selection_nodes),
        tr.formula,
        eco_g,
        sd
    )
end

function _transportability_morphism_impl(
        sd::ECI.SelectionDiagram;
        treatment = nothing,
        outcome = nothing,
        target_covariates::Union{Nothing, AbstractVector{Symbol}} = nothing,
        source_name::Symbol = :source_ecosystem,
        target_name::Symbol = :target_ecosystem
    )
    if treatment !== nothing && outcome !== nothing
        return _transportability_morphism_impl(
            sd, treatment, outcome;
            target_covariates = target_covariates,
            source_name = source_name,
            target_name = target_name
        )
    end
    shifted = _shifted_mechanisms(sd)
    eco_g = _build_causal_eco_graph(sd.graph.vertices, sd.graph.directed)
    direct = isempty(sd.selection_nodes)
    mode = direct ? :direct : :selection_shifted
    formula = direct ? "direct structural identity" :
        "selection shift on " * join(shifted, ", ")
    return TransportabilityMorphism(
        source_name,
        target_name,
        Symbol[],
        Symbol[],
        copy(sd.selection_nodes),
        shifted,
        direct,
        mode,
        Symbol[],
        copy(sd.selection_nodes),
        formula,
        eco_g,
        sd
    )
end

_handles_lawvere(x) = (x isa ECI.AbstractCausalGraph) || (x isa ECI.SWIG)

function _as_lawvere_impl(g::ECI.AbstractCausalGraph; name::Symbol = :causal_graph_paths)
    admg = ECI.ADMG(g)
    nodes = copy(admg.vertices)
    n = length(nodes)
    idx = Dict(v => i for (i, v) in enumerate(nodes))
    D = fill(Inf, n, n)
    for i in 1:n
        D[i, i] = 0.0
    end
    for (u, v) in admg.directed
        D[idx[u], idx[v]] = 1.0
    end
    return tropical_closure(LawvereCategory(nodes, D; name = name))
end

function _as_lawvere_impl(sw::ECI.SWIG; name::Symbol = :swig_paths)
    return _as_lawvere_impl(sw.graph; name = name)
end

end # module CategoricalEcologyCausalInferenceExt
