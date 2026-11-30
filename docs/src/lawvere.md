```@meta
CurrentModule = CategoricalEcology
```

# Lawvere Categories, Polymatroids, Presheaves & Pipelines

## Lawvere ``[0, \infty]``-Enriched Categories

[`LawvereCategory`](@ref) unifies both symmetric ecological metrics (effective resistance,
least-cost distance, phylogenetic cophenetic distance, Bray–Curtis / Gower dissimilarities,
total-variation expert disagreement) and asymmetric directed cost structures (anisotropic
wildfire MTT travel times, dendritic river passabilities, causal DAG paths) via
[`as_lawvere_category`](@ref), [`check_lawvere_axioms`](@ref), [`tropical_compose`](@ref),
[`tropical_closure`](@ref), Leinster's [`change_of_base`](@ref), and
[`enriched_magnitude`](@ref).

## Polymatroids, Spatial Presheaves, Belief Coalgebras & Pipelines

- [`PolymatroidFunctor`](@ref) / [`as_polymatroid`](@ref): exact Faith's PD polymatroid
  submodularity (`BiodiversityMetrics.PhyloTree`).
- [`SpatialPresheaf`](@ref) / [`check_presheaf_naturality`](@ref): contravariant
  restriction naturality of species distribution predictions (`EcologicalDistributionModels`).
- [`BeliefCoalgebra`](@ref) / [`bellman_lens`](@ref): Bayesian belief coalgebras and
  stochastic Bellman lenses (`AdaptiveManagement`).
- [`EcologicalPipeline`](@ref) / [`compose_coarsening_bounds`](@ref): associative
  cross-scale coarsening-bound and provenance composition (`ResilienceCore`).
