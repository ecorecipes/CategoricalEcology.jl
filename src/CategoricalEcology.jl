"""
    CategoricalEcology

Unified applied-category-theory companion package for the `ecorecipes` Julia 1.13
ecological modeling suite, keeping all domain core packages strictly Catlab-free,
GATlab-free, ACSets-free, and proof-free while offering one cohesive categorical interface
across scales:

- **Structured & Decorated Cospans** (`src/cospans.jl`, `src/petri.jl`): Catlab ACSet schemas
  [`EcologicalGraph`](@ref), [`StockFlowNet`](@ref), and [`PetriNet`](@ref), common
  supertype [`AbstractOpenEcologicalSystem`](@ref), and concrete open systems
  [`OpenResistorCospan`](@ref) (`LandscapeConnectivity.jl`), [`OpenReserveCospan`](@ref)
  (`ConservationPlanning.jl`), [`OpenStockFlowCospan`](@ref) (`EcosystemEnergetics.jl`),
  [`OpenWatershedCospan`](@ref) and [`OpenFireCospan`](@ref) (`LandscapeDisturbance.jl`),
  [`OpenBipartiteCospan`](@ref) (`BipartiteEcologicalNetworks.jl`),
  [`OpenTransferCospan`](@ref) (`EcologicalMetaAnalysis.jl`),
  [`OpenPetriCospan`](@ref) (`LogicalEcologicalNetworks.jl` & native Baez–Pollard
  mass-action Petri nets), and [`OpenKnowledgeGraphCospan`](@ref)
  (`EcologicalKnowledgeGraphs.jl` typed knowledge graphs & signed `bbnet` networks), all
  supporting unified `compose` (also via qualified `Catlab.Theories.⋅`), `otimes` (`⊗`),
  `oapply`, `dom`, `codom`, `apex`, `legs`, and `feet`.
- **Lawvere `[0, ∞]`-Enriched Categories** (`src/lawvere.jl`): [`LawvereCategory`](@ref),
  [`check_lawvere_axioms`](@ref), [`tropical_compose`](@ref), [`tropical_closure`](@ref),
  Leinster [`change_of_base`](@ref) and [`enriched_magnitude`](@ref), lifted uniformly via
  [`as_lawvere_category`](@ref).
- **Polymatroids, Presheaves, Coalgebras, Monoids, Optics & Pipelines** (`src/functors.jl`):
  [`PolymatroidFunctor`](@ref) (`BiodiversityMetrics.jl`), [`SpatialPresheaf`](@ref)
  (`EcologicalDistributionModels.jl`), [`BeliefCoalgebra`](@ref) (`AdaptiveManagement.jl`),
  [`BottleneckRetentionMonoid`](@ref) and [`DirectionalAdaptiveFunctor`](@ref)
  (`EffectivePopulationSize.jl`), [`ProvenanceGradeLattice`](@ref) (`ModelProvenance.jl`),
  [`MetaPoolingFunctor`](@ref) (`EcologicalMetaAnalysis.jl`),
  [`MarkovInterventionDiagram`](@ref) and [`TransportabilityMorphism`](@ref)
  (`EcologicalCausalInference.jl`), [`SelectionTradeoffOptic`](@ref)
  (`AssistedAdaptationDesign.jl`), [`ShapleyAllocationFunctor`](@ref)
  (`EcologicalSensitivity.jl`), and cross-scale [`EcologicalPipeline`](@ref) with
  associative `ResilienceCore.CoarseningBound` composition.
- **Conception Presheaves & Conceptual Slippage** (`src/conception_presheaf.jl`):
  [`ConceptionPresheaf`](@ref), [`conception_presheaf`](@ref),
  [`optimal_subpresheaf`](@ref), [`conception_global_sections`](@ref),
  [`ConceptualSlippageReport`](@ref), [`check_conceptual_slippage`](@ref), and
  [`commitment_presheaf_audit`](@ref) operationalising Newman & Peres-Neto (2026,
  *Ecological Monographs*, `10.1002/ecm.70098`, Fig. 3).
- **Exact Rational Lean 4 Certificates** (`src/certificates.jl` + `proofs/`): eleven
  machine-checkable JSON certificate schemas verified by `lake exe check_certificate`.
"""
module CategoricalEcology

using ACSets
using ACSets: @acset_type, add_part!, parts, subpart, nparts
using Catlab
using Catlab.CategoricalAlgebra
using Catlab.WiringDiagrams: UndirectedWiringDiagram, boxes, junction
using JSON
using LinearAlgebra
using ResilienceCore
using SparseArrays

import Catlab.Theories: compose, otimes, dom, codom, munit, ⋅, ⊗
import Catlab.CategoricalAlgebra: apex, legs, feet
import Catlab.WiringDiagrams: oapply, ports

include("errors.jl")
include("cospans.jl")
include("petri.jl")
include("knowledge_graph.jl")
include("lawvere.jl")
include("functors.jl")
include("stockflow_semantics.jl")
include("conception_presheaf.jl")
include("certificates.jl")

# Errors
export CategoricalEcologyError, MissingEcologyExtensionError,
    CospanInterfaceError, CertificateValidationError

# Catlab ACSet schemas & unified open-system interface
export SchEcologicalGraph, EcologicalGraph, SchStockFlow, StockFlowNet,
    SchPetriNet, PetriNet
export AbstractOpenEcologicalSystem, EcologyInterface
export OpenResistorCospan, open_resistor_cospan, kron_reduce, effective_resistance_matrix
export OpenReserveCospan, open_reserve_cospan, pareto_minkowski_sum, pareto_frontier_value
export OpenStockFlowCospan, open_stock_flow_cospan, is_mass_conserving, leontief_morphism,
    oapply_stockflow, StockFlowODE, stockflow_ode_rhs, SpatialStockFlowSystem,
    spatial_laplacian_cospan, couple_spatial_stockflow, stratify_stockflow
export OpenEcoEvoCospan, open_eco_evo_cospan, eco_evo_ode_rhs,
    coevolutionary_asymmetry_index
export OpenWatershedCospan, open_watershed_cospan
export OpenFireCospan, open_fire_cospan, closure_operator
export OpenBipartiteCospan, open_bipartite_cospan, barber_modularity_audit,
    mutualistic_feasibility_cone
export OpenTransferCospan, meta_transfer_cospan
export OpenPetriCospan, open_petri_cospan, stoichiometry_matrix, check_pinvariant,
    mass_action_ode, to_petri_net, check_boolecube_petri_commutation,
    check_sign_functor_naturality, to_stockflow_net
export OpenKnowledgeGraphCospan, open_knowledge_graph_cospan,
    to_ecological_graph, to_open_ecological_graph
export compose, otimes, dom, codom, munit, apex, legs, feet, oapply, ⊗

# Lawvere [0, ∞]-enriched categories & Leinster change of base
export LawvereCategory, triangle_defect, check_lawvere_axioms,
    tropical_compose, tropical_closure, change_of_base,
    enriched_magnitude, as_lawvere_category

# Polymatroids, presheaves, coalgebras, retention monoids, optics & cross-scale pipelines
export PolymatroidFunctor, polymatroid_rank, check_submodularity, as_polymatroid
export SpatialPresheaf, as_spatial_presheaf, check_presheaf_naturality
export BeliefCoalgebra, as_belief_coalgebra, bellman_lens
export EcologicalPipeline, compose_coarsening_bounds, total_pipeline_error
export BottleneckRetentionMonoid, bottleneck_monoid, cumulative_retention,
    harmonic_effective_size, exact_effective_size, check_bottleneck_bound
export DirectionalAdaptiveFunctor, as_adaptive_functor, directional_adaptive_variance,
    check_loewner_drift
export ProvenanceGradeLattice, meet_evidence_grade, provenance_enriched_pipeline,
    check_provenance_monotonicity
export MetaPoolingFunctor, meta_pooling_morphism, check_pooling_convexity
export MarkovInterventionDiagram, markov_intervention_diagram, check_do_naturality,
    TransportabilityMorphism, transportability_morphism
export SelectionTradeoffOptic, selection_tradeoff_optic, compose_adaptation_bottlenecks
export ShapleyAllocationFunctor, shapley_allocation_functor, check_shapley_efficiency,
    check_sensitivity_voi_naturality

# Conception presheaves, conceptual slippage & normative commitment audits (Wave 8)
export ConceptionPresheaf, conception_presheaf, optimal_subpresheaf,
    conception_global_sections, ConceptualSlippageReport, check_conceptual_slippage,
    commitment_presheaf_audit

# Exact rational Lean 4 certificate schemas & exporters
export VCG_CERTIFICATE_SCHEMA, SHAPLEY_CORE_CERTIFICATE_SCHEMA,
    FAITH_PD_CERTIFICATE_SCHEMA, MTT_MONOTONICITY_CERTIFICATE_SCHEMA,
    POOLING_BAYESIANITY_CERTIFICATE_SCHEMA, BLACKWELL_MONITORING_CERTIFICATE_SCHEMA,
    BOTTLENECK_NE_CERTIFICATE_SCHEMA, BIPARTITE_MODULARITY_CERTIFICATE_SCHEMA,
    PROVENANCE_POOLING_CERTIFICATE_SCHEMA, CONCEPTION_SLIPPAGE_CERTIFICATE_SCHEMA,
    BOOLEAN_PETRI_CERTIFICATE_SCHEMA
export export_vcg_certificate, export_shapley_core_certificate,
    export_faith_pd_certificate, export_mtt_monotonicity_certificate,
    export_pooling_bayesianity_certificate, export_blackwell_monitoring_certificate,
    export_bottleneck_ne_certificate, export_bipartite_modularity_certificate,
    export_provenance_pooling_certificate, export_conception_slippage_certificate,
    export_boolean_petri_certificate

end # module CategoricalEcology
