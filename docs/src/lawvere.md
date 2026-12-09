```@meta
CurrentModule = CategoricalEcology
```

# Lawvere Categories, Polymatroids, Presheaves & Pipelines

## Lawvere ``[0, \infty]``-Enriched Categories

[`LawvereCategory`](@ref) unifies both symmetric ecological metrics (effective resistance,
least-cost distance, phylogenetic cophenetic distance, Bray–Curtis / Gower dissimilarities,
total-variation expert disagreement) and asymmetric directed cost structures (anisotropic
wildfire MTT travel times, dendritic river passabilities, causal DAG paths, and typed
ecological knowledge graphs / signed `bbnet` networks) via
[`as_lawvere_category`](@ref), [`check_lawvere_axioms`](@ref), [`tropical_compose`](@ref),
[`tropical_closure`](@ref), Leinster's [`change_of_base`](@ref), and
[`enriched_magnitude`](@ref).

## Polymatroids, Spatial Presheaves, Belief Coalgebras, Retention Monoids & Pipelines

- [`PolymatroidFunctor`](@ref) / [`as_polymatroid`](@ref): exact Faith's PD polymatroid
  submodularity (`BiodiversityMetrics.PhyloTree`).
- [`SpatialPresheaf`](@ref) / [`check_presheaf_naturality`](@ref): contravariant
  restriction naturality of species distribution predictions (`EcologicalDistributionModels`).
- [`BeliefCoalgebra`](@ref) / [`bellman_lens`](@ref): Bayesian belief coalgebras and
  stochastic Bellman lenses (`AdaptiveManagement`).
- [`BottleneckRetentionMonoid`](@ref) / [`bottleneck_monoid`](@ref): monoidal cumulative
  variance retention homomorphism (`Q(xs ++ ys) = Q(xs) * Q(ys)`) and AM-GM bottleneck bound
  ([`check_bottleneck_bound`](@ref)), paired with [`DirectionalAdaptiveFunctor`](@ref) /
  [`as_adaptive_functor`](@ref) and [`check_loewner_drift`](@ref) (`EffectivePopulationSize`).
- [`EcologicalPipeline`](@ref) / [`compose_coarsening_bounds`](@ref): associative
  cross-scale coarsening-bound and provenance composition (`ResilienceCore`).
- [`ProvenanceGradeLattice`](@ref) / [`meet_evidence_grade`](@ref) /
  [`provenance_enriched_pipeline`](@ref) / [`check_provenance_monotonicity`](@ref):
  bounded meet-semilattice composition of parameter evidence grades with absorbing
  `:knowledge_gap` (`ModelProvenance`).
- [`MetaPoolingFunctor`](@ref) / [`meta_pooling_morphism`](@ref) /
  [`check_pooling_convexity`](@ref): fixed- and random-effects inverse-variance pooling as
  a convex barycentre contraction in the Lawvere metric space (`EcologicalMetaAnalysis`).
- [`MarkovInterventionDiagram`](@ref) / [`markov_intervention_diagram`](@ref) /
  [`check_do_naturality`](@ref) / [`TransportabilityMorphism`](@ref) /
  [`transportability_morphism`](@ref): Pearl graph surgery, Richardson–Robins SWIGs, and
  Bareinboim–Pearl cross-ecosystem selection diagrams (`EcologicalCausalInference`).
- [`SelectionTradeoffOptic`](@ref) / [`selection_tradeoff_optic`](@ref) /
  [`compose_adaptation_bottlenecks`](@ref): multivariate Bulmer/`G × E` selection optics
  coupled with Ryman–Laikre multi-generation retention monoids (`AssistedAdaptationDesign`).
- [`ShapleyAllocationFunctor`](@ref) / [`shapley_allocation_functor`](@ref) /
  [`check_shapley_efficiency`](@ref) / [`check_sensitivity_voi_naturality`](@ref):
  correlated-input Shapley variance conservation (`∑ Sh_i = 1`) and epistemic VOI rank
  naturality diagnostics (`EcologicalSensitivity`).
- [`ConceptionPresheaf`](@ref) / [`conception_presheaf`](@ref) /
  [`optimal_subpresheaf`](@ref) / [`conception_global_sections`](@ref) /
  [`ConceptualSlippageReport`](@ref) / [`check_conceptual_slippage`](@ref) /
  [`commitment_presheaf_audit`](@ref): finite conception presheaves over rival ecological
  operationalisations (Newman & Peres-Neto, 2026, *Ecological Monographs*, Fig. 3),
  diagnosing broken-naturality conceptual slippage, conception-unanimous global sections,
  pluralistic biodiversity dashboards (`BiodiversityMetrics`), and normative commitment
  ledgers (`ModelProvenance`).
