module CategoricalEcologyModelProvenanceExt

using CategoricalEcology
using CategoricalEcology: EcologicalPipeline, MetaPoolingFunctor, ProvenanceGradeLattice,
    check_provenance_monotonicity, meet_evidence_grade, provenance_enriched_pipeline
import ModelProvenance as MP

function CategoricalEcology.ProvenanceGradeLattice(
        ledger::MP.EvidenceLedger;
        name::Symbol = ledger.id
    )
    grades = Symbol[p.grade for p in ledger.parameters]
    pnames = Symbol[p.name for p in ledger.parameters]
    return ProvenanceGradeLattice(grades; parameter_names = pnames, name = name)
end

function CategoricalEcology.ProvenanceGradeLattice(
        params::AbstractVector{MP.LiteratureParameter};
        name::Symbol = :provenance_lattice
    )
    grades = Symbol[p.grade for p in params]
    pnames = Symbol[p.name for p in params]
    return ProvenanceGradeLattice(grades; parameter_names = pnames, name = name)
end

function CategoricalEcology.meet_evidence_grade(
        p1::MP.LiteratureParameter,
        p2::MP.LiteratureParameter
    )::Symbol
    return meet_evidence_grade(p1.grade, p2.grade)
end

function CategoricalEcology.meet_evidence_grade(ledger::MP.EvidenceLedger)::Symbol
    return meet_evidence_grade(Symbol[p.grade for p in ledger.parameters])
end

function _provenance_enriched_pipeline_impl(
        pipeline::EcologicalPipeline,
        ledger::MP.EvidenceLedger
    )
    lat = ProvenanceGradeLattice(ledger)
    return provenance_enriched_pipeline(pipeline, lat)
end

function _check_provenance_monotonicity_impl(ledgers)
    lats = ProvenanceGradeLattice[]
    for item in ledgers
        if item isa ProvenanceGradeLattice
            push!(lats, item)
        elseif item isa MP.EvidenceLedger
            push!(lats, ProvenanceGradeLattice(item))
        elseif item isa AbstractVector{MP.LiteratureParameter}
            push!(lats, ProvenanceGradeLattice(item))
        else
            throw(
                ArgumentError(
                    "unsupported ledger element of type $(typeof(item)) in check_provenance_monotonicity"
                )
            )
        end
    end
    return check_provenance_monotonicity(lats)
end

function CategoricalEcology.export_provenance_pooling_certificate(
        dest,
        ledger::MP.EvidenceLedger,
        effects::AbstractVector{<:Real},
        variances::AbstractVector{<:Real}
    )
    grades = Symbol[p.grade for p in ledger.parameters]
    return CategoricalEcology.export_provenance_pooling_certificate(
        dest, grades, effects, variances
    )
end

function CategoricalEcology.export_provenance_pooling_certificate(
        dest,
        ledger::MP.EvidenceLedger,
        F::MetaPoolingFunctor;
        denominator_limit::Integer = 10_000
    )
    lat = ProvenanceGradeLattice(ledger)
    return CategoricalEcology.export_provenance_pooling_certificate(
        dest, lat, F; denominator_limit = denominator_limit
    )
end

end # module CategoricalEcologyModelProvenanceExt
