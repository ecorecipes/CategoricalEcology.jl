# CategoricalEcology.jl

Unified applied-category-theory companion package for the `ecorecipes` Julia 1.13
ecological modelling ecosystem (Waves 1–3).

All domain packages (`LandscapeConnectivity.jl`, `LandscapeDisturbance.jl`,
`ConservationPlanning.jl`, `EcosystemEnergetics.jl`, `BiodiversityMetrics.jl`,
`EcologicalDistributionModels.jl`, `AdaptiveManagement.jl`, `EcologicalMonitoring.jl`,
`ExpertElicitation.jl`, `BayesianNetworkLearning.jl`, `SocioEcologicalGames.jl`,
`WildlifeEpidemiology.jl`, `PopulationViability.jl`, `BipartiteEcologicalNetworks.jl`,
`EffectivePopulationSize.jl`, `ModelProvenance.jl`, `EcologicalMetaAnalysis.jl`,
`EcologicalCausalInference.jl`, `AssistedAdaptationDesign.jl`,
`EcologicalSensitivity.jl`) stay strictly **Catlab-free,
GATlab-free, ACSets-free, and proof-free**. Loading `CategoricalEcology.jl` alongside
any subset of them (up to all 21 weak-dependency extensions simultaneously) activates
zero-overwrite weak-dependency extensions providing one cohesive categorical interface
across spatial, trophic, mutualistic, phylogenetic, population-genetic, meta-analytic,
causal, assisted-adaptation, sensitivity, provenance, monitoring, and governance scales:

- **Structured & Decorated Cospans**: Catlab ACSet schemas `EcologicalGraph` and
  `StockFlowNet`, common supertype `AbstractOpenEcologicalSystem`, and concrete open
  systems `OpenResistorCospan` (with exact Baez–Fong `kron_reduce` and Catlab `@relation`
  UWD `oapply`), `OpenReserveCospan` (boundary gluing + lax monoidal
  `pareto_minkowski_sum`), `OpenStockFlowCospan` (stoichiometric conservation
  `is_mass_conserving` + `SubStoch` `leontief_morphism`), `OpenWatershedCospan`,
  `OpenFireCospan`, `OpenBipartiteCospan` (bipartite-preserving gluing,
  `barber_modularity_audit`, and `mutualistic_feasibility_cone`), and
  `OpenTransferCospan` (cross-taxon proxy transfer gluing via `meta_transfer_cospan`).
- **Lawvere `[0, ∞]`-Enriched Categories**: `LawvereCategory` (symmetric and asymmetric),
  `check_lawvere_axioms`, `tropical_compose`, `tropical_closure`, and Leinster's
  `change_of_base` and `enriched_magnitude` via one unified `as_lawvere_category` lifter.
- **Polymatroids, Presheaves, Coalgebras, Retention Monoids, Optics & Cross-Scale Pipelines**:
  `PolymatroidFunctor` (Faith's PD), `SpatialPresheaf` (SDM restriction naturality),
  `BeliefCoalgebra` / `bellman_lens` (MDP/POMDP adaptive management),
  `BottleneckRetentionMonoid` / `DirectionalAdaptiveFunctor` (temporal bottleneck retention
  and adaptive variance), `ProvenanceGradeLattice` (`meet_evidence_grade` &
  `check_provenance_monotonicity`), `MetaPoolingFunctor` (`check_pooling_convexity`),
  `MarkovInterventionDiagram` / `TransportabilityMorphism` (`check_do_naturality`),
  `SelectionTradeoffOptic` (`compose_adaptation_bottlenecks`),
  `ShapleyAllocationFunctor` (`check_shapley_efficiency` &
  `check_sensitivity_voi_naturality`), `ConceptionPresheaf` (`conception_presheaf`,
  `optimal_subpresheaf`, `conception_global_sections`, `check_conceptual_slippage`, and
  `commitment_presheaf_audit` operationalising Newman & Peres-Neto 2026, Fig. 3), and
  `EcologicalPipeline` with associative `ResilienceCore.CoarseningBound` composition.
- **Machine-Checked Lean 4 Proofs & JSON Certificates (`proofs/`)**: Lean 4.30 formal proofs
  of Faith's PD polymatroid submodularity, tropical wildfire MTT monotonicity, external
  Bayesianity of logarithmic opinion pooling (Genest 1984), Blackwell monitoring
  garbling dominance, temporal bottleneck `N_e` AM-GM bounds and directional adaptive
  variance, Barber bipartite modularity null-model balance / feasibility cone convexity /
  NODF bounds, Wave 7 evidence-grade meet-semilattice / IVW pooling convexity / exact
  permutation Shapley efficiency / Ryman–Laikre retention sub-multiplicativity, and Wave 8
  conception presheaves / broken-naturality conceptual slippage / global-section convex
  stability / conservation trolley counterexample, plus `lake exe check_certificate`
  verifying ten exact rational JSON certificate schemas exported directly from Julia.

## Quick Start

```julia
using CategoricalEcology
using LandscapeConnectivity

s1 = ResistanceSurface([1.0 2.0; 1.5 1.0]; cell_size=1.0)
s2 = ResistanceSurface([1.0 1.0; 2.0 1.5]; cell_size=1.0)
c1 = open_resistor_cospan(s1; name=:west, ports=(:west, :east))
c2 = open_resistor_cospan(s2; name=:east, ports=(:west, :east))

comp = compose(c1, c2)
R_direct = effective_resistance_matrix(kron_reduce(comp))
R_factor = effective_resistance_matrix(kron_reduce(compose(kron_reduce(c1), kron_reduce(c2))))
```

## Licence

MIT Licence. See [`LICENSE`](LICENSE).
