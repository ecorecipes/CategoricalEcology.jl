module CategoricalEcologyMetaAnalysisExt

using CategoricalEcology
using CategoricalEcology: MetaPoolingFunctor, OpenTransferCospan, ProvenanceGradeLattice,
    as_lawvere_category, check_pooling_convexity, meta_pooling_morphism,
    meta_transfer_cospan, _build_transfer_graph
import EcologicalMetaAnalysis as EMA

function _meta_pooling_morphism_impl(
        res::EMA.MetaAnalysisResult;
        name::Symbol = Symbol(:meta_, res.method)
    )
    snames = Symbol[Symbol(s) for s in res.study_labels]
    return MetaPoolingFunctor(
        res.yi, res.vi;
        tau2 = res.tau2,
        study_names = snames,
        method = res.method,
        name = name
    )
end

function _check_pooling_convexity_impl(
        res::EMA.MetaAnalysisResult;
        atol::Real = 1.0e-10
    )
    return check_pooling_convexity(meta_pooling_morphism(res); atol = atol)
end

function _taxon_symbol(s::AbstractString, fallback::Symbol)::Symbol
    stripped = strip(String(s))
    isempty(stripped) && return fallback
    return Symbol(replace(stripped, r"\s+" => "_"))
end

function _meta_transfer_cospan_impl(
        ptm::EMA.ProxyTransferModel;
        name::Union{Nothing, Symbol} = nothing
    )
    src = _taxon_symbol(ptm.source_taxon, :source_taxon)
    tgt = _taxon_symbol(ptm.target_taxon, :target_taxon)
    nm = name === nothing ? Symbol(src, :_to_, tgt) : name
    penalty = (ptm.shift_upper - ptm.shift_lower) + ptm.predictive_sd
    nodes = src === tgt ? Symbol[src] : Symbol[src, tgt]
    edges = src === tgt ?
        Tuple{Int, Int, Symbol, Float64}[(1, 1, nm, penalty)] :
        Tuple{Int, Int, Symbol, Float64}[(1, 2, nm, penalty)]
    g = _build_transfer_graph(nodes, edges)
    return OpenTransferCospan(
        nm, g, nodes, Symbol[src], Symbol[tgt],
        ptm.mu, ptm.se, ptm.tau2,
        ptm.shift_lower, ptm.shift_upper, ptm.variance_inflation,
        ptm.predictive_mean_lower, ptm.predictive_mean_upper,
        ptm.predictive_sd, ptm.interval_lower, ptm.interval_upper,
        ptm
    )
end

_handles_lawvere(x) = (x isa EMA.MetaAnalysisResult) || (x isa EMA.ProxyTransferModel)

function _as_lawvere_impl(res::EMA.MetaAnalysisResult; kwargs...)
    return as_lawvere_category(meta_pooling_morphism(res); kwargs...)
end

function _as_lawvere_impl(ptm::EMA.ProxyTransferModel; kwargs...)
    return as_lawvere_category(meta_transfer_cospan(ptm); kwargs...)
end

function CategoricalEcology.export_provenance_pooling_certificate(
        dest,
        grades::AbstractVector{Symbol},
        res::EMA.MetaAnalysisResult;
        denominator_limit::Integer = 10_000
    )
    lat = ProvenanceGradeLattice(grades)
    F = meta_pooling_morphism(res)
    return CategoricalEcology.export_provenance_pooling_certificate(
        dest, lat, F; denominator_limit = denominator_limit
    )
end

function CategoricalEcology.export_provenance_pooling_certificate(
        dest,
        lat::ProvenanceGradeLattice,
        res::EMA.MetaAnalysisResult;
        denominator_limit::Integer = 10_000
    )
    F = meta_pooling_morphism(res)
    return CategoricalEcology.export_provenance_pooling_certificate(
        dest, lat, F; denominator_limit = denominator_limit
    )
end

end # module CategoricalEcologyMetaAnalysisExt
