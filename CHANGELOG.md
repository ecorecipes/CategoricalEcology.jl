# Changelog

All notable changes to `CategoricalEcology.jl` are documented in this file.

## [0.1.6] - 2026-12-09

### Added
- **Wave 11D — `EcologicalKnowledgeGraphs.jl` Weak-Dependency Extension #23 (`CategoricalEcologyKnowledgeGraphsExt`):**
  - Added [`OpenKnowledgeGraphCospan`](@ref) (`<: AbstractOpenEcologicalSystem`), backed by Catlab [`EcologicalGraph`](@ref) (`SchEcologicalGraph`), supporting unified `compose` (and qualified `Catlab.Theories.⋅`), `otimes` (`⊗`), Catlab `@relation` `oapply`, `dom`, `codom`, `apex`, `legs`, `feet`, `ports`, and directed shortest-path [`as_lawvere_category`](@ref) (`:unit`, `:weight`, `:abs_weight`).
  - Added [`open_knowledge_graph_cospan`](@ref), [`to_ecological_graph`](@ref), and [`to_open_ecological_graph`](@ref) lifting `EcologicalKnowledgeGraphs.EcoKnowledgeGraph` (with relation/kind filtering, entity labels, entity kinds, and attached `ModelProvenance` `evidence_ledger` / `commitment_ledger` preservation and deduplicated merging across composition) and signed `EcologicalKnowledgeGraphs.BBNetModel` (`-4:4` signed weights with `:facilitates` / `:suppresses` / `:neutral` edge labels).
  - Added direct zero-overwrite `ProvenanceGradeLattice(g::EcoKnowledgeGraph)` and `as_lawvere_category` lifts for `EcoKnowledgeGraph` and `BBNetModel`.
  - Expanded the live cross-ecosystem bridge test suite (`test/bridges/runtests.jl`) to **23 simultaneous weak-dependency extensions** verified under `--warn-overwrite=yes` with 0 export clashes and 0 method overwrites.

## [0.1.5] - 2026-12-06

### Added
- **Wave 9.3:** Native Catlab/ACSets `SchPetriNet`, `PetriNet`, `OpenPetriCospan`, `stoichiometry_matrix`, `check_pinvariant`, exact rational `mass_action_ode`, zero-overwrite weak-dependency extension #22 (`LogicalEcologicalNetworks.jl`: `to_petri_net`, `check_boolecube_petri_commutation`, `check_sign_functor_naturality`, `to_stockflow_net`), Lean 4.30 formal proofs (`Finite/Wave9BooleanPetri.lean`), and `boolean-petri-correspondence/1` certificate exporter.

## [0.1.4] - 2026-12-05

### Added
- **Wave 8.3B:** `ConceptionPresheaf`, `optimal_subpresheaf`, `conception_global_sections`, `check_conceptual_slippage`, `commitment_presheaf_audit`, Lean 4.30 formal proofs (`Finite/Wave8ContestedConcepts.lean`), and `conception-slippage/1` certificate exporter.

## [0.1.3] - 2026-12-04

### Added
- **Wave 7:** Five zero-overwrite weak-dependency extensions (16 → 21: `ModelProvenance`, `EcologicalMetaAnalysis`, `EcologicalCausalInference`, `AssistedAdaptationDesign`, `EcologicalSensitivity`), `OpenTransferCospan`, Lean 4.30 proofs (`Finite/Wave7Categorical.lean`), and `provenance-pooling-bound/1`.

## [0.1.2] - 2026-12-01

### Changed
- Unexported `⋅` operator to eliminate `LinearAlgebra.⋅` clash, unified `check_*` `all_pass` fields, and standardised `scale=` kwarg in spatial presheaf checks.

## [0.1.1] - 2026-12-01

### Added
- **Wave 5b:** `BipartiteEcologicalNetworks` (`OpenBipartiteCospan`, Barber modularity & feasibility cone) and `EffectivePopulationSize` (`BottleneckRetentionMonoid`, `DirectionalAdaptiveFunctor`) extensions and Lean 4.30 proofs.

## [0.1.0] - 2026-11-30

### Added
- Initial release: unified Catlab/ACSets open cospans, Lawvere `[0, ∞]`-enriched categories, 14 weak-dependency extensions, and Lean 4.30 formal verification & JSON certificate suite.
