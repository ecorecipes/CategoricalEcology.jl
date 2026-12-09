# CLAUDE.md — CategoricalEcology.jl

## Role in `ecorecipes`

`CategoricalEcology.jl` is the **unified Catlab/ACSets and Lean 4 companion package** for
Waves 1–3 of the `ecorecipes` Julia 1.13 ecosystem. Per ADR 0009, every Wave 1–3 domain
package remains strictly Catlab-free, GATlab-free, ACSets-free, and proof-free; all
categorical composition (`compose`, `otimes`, `oapply`, `dom`, `codom`, `apex`, `legs`,
`feet`) and Wave 1–3 Lean 4 proof modules live here and in weak-dependency extensions under
`ext/`.

## Architecture

- `src/errors.jl`: `CategoricalEcologyError`, `MissingEcologyExtensionError`,
  `CospanInterfaceError`, `CertificateValidationError`.
- `src/cospans.jl`: `SchEcologicalGraph`/`EcologicalGraph`, `SchStockFlow`/`StockFlowNet`,
  `AbstractOpenEcologicalSystem`, `EcologyInterface`, `OpenResistorCospan`,
  `OpenReserveCospan`, `OpenStockFlowCospan`, `OpenWatershedCospan`, `OpenFireCospan`,
  `OpenBipartiteCospan`, `OpenTransferCospan`.
- `src/petri.jl`: native Catlab/ACSets `SchPetriNet`/`PetriNet`, `OpenPetriCospan`,
  `open_petri_cospan`, `stoichiometry_matrix`, `check_pinvariant`, `mass_action_ode`, plus
  weakdep extension entry points `to_petri_net`, `check_boolecube_petri_commutation`,
  `check_sign_functor_naturality`, and `to_stockflow_net`.
- `src/knowledge_graph.jl`: `OpenKnowledgeGraphCospan`, `open_knowledge_graph_cospan`,
  `to_ecological_graph`, and `to_open_ecological_graph` (backed by `SchEcologicalGraph` /
  `EcologicalGraph` with entity labels/kinds, relation types, signed weights, and attached
  `ModelProvenance` ledger merging).
- `src/lawvere.jl`: `LawvereCategory`, `triangle_defect`, `check_lawvere_axioms`,
  `tropical_compose`, `tropical_closure`, `change_of_base`, `enriched_magnitude`,
  `as_lawvere_category`.
- `src/functors.jl`: `PolymatroidFunctor`, `SpatialPresheaf`, `BeliefCoalgebra`,
  `BottleneckRetentionMonoid`, `DirectionalAdaptiveFunctor`, `ProvenanceGradeLattice`,
  `MetaPoolingFunctor`, `MarkovInterventionDiagram`, `TransportabilityMorphism`,
  `SelectionTradeoffOptic`, `ShapleyAllocationFunctor`, `EcologicalPipeline`,
  `compose_coarsening_bounds`.
- `src/conception_presheaf.jl`: `ConceptionPresheaf`, `conception_presheaf`,
  `optimal_subpresheaf`, `conception_global_sections`, `ConceptualSlippageReport`,
  `check_conceptual_slippage`, `commitment_presheaf_audit` (Wave 8, Newman & Peres-Neto
  2026, Fig. 3).
- `src/certificates.jl`: Eleven exact `Rational{BigInt}` pre-verified JSON certificate
  exporters paired with `proofs/CheckCertificate.lean`.
- `ext/`: 23 zero-overwrite weak-dependency extensions covering Waves 1–11 and
  `CategoricalDecisionAnalysis`.
- `proofs/`: Lean 4.30 library `CategoricalEcologyProofs` + executable `check_certificate`
  (sharing `../../.lake-packages`, path-requiring `FiniteKernels.jl/proofs`,
  `DecisionAnalysis.jl/proofs`, and `AlgebraicGames.jl/proofs`).

## Commands

```bash
julia +1.13 --project=. -e 'using Pkg; Pkg.test()'
julia +1.13 --project=docs docs/make.jl --no-deploy
cd proofs && lake build --wfail && lake build check_certificate && lake env lean Audit.lean
```

## Non-Negotiable Rules

1. Never add Catlab, GATlab, ACSets, or `proofs/` into Wave 1–3 domain repos.
2. Never put weakdep-only packages in `[sources]` of the root `Project.toml`.
3. Never trust floats in certificate exporters: verify exact `Rational{BigInt}` invariants
   before writing JSON.
4. Always `cd proofs` before invoking `lake` or `lean` (so `elan` reads `v4.30.0`).
5. Zero `sorry`, `axiom`, `native_decide`, or `aesop` in `proofs/`; audit every theorem
   in `proofs/Audit.lean`.
