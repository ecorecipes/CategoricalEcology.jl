# CategoricalEcology.jl — Lean 4.30 Proofs & Certificate Checker

Machine-checked Lean 4.30 formalisation for Waves 1–3 of the `ecorecipes` ecosystem,
sharing the sibling `../../.lake-packages` Mathlib v4.30.0 checkout and importing
`FiniteKernelsProofs` and `DecisionAnalysisProofs` without duplication.

## Modules

- `CategoricalEcologyProofs/Finite/FaithPD.lean` — Faith's Phylogenetic Diversity
  polymatroid axioms (`faithPD_empty`, `faithPD_nonneg`, `faithPD_monotone`,
  `faithPD_submodular`, `faithPD_diminishing_returns`, `faithPD_subadditive`).
- `CategoricalEcologyProofs/Finite/TropicalMTT.lean` — Anisotropic tropical `(min, +)`
  wildfire MTT fuel-break delay monotonicity (`mttIter_mono_cost`), ignition antitonicity
  (`mttIter_mono_init`), and asymmetric Lawvere triangle inequality (`mttFixedPoint_triangle`).
- `CategoricalEcologyProofs/Finite/OpinionPooling.lean` — Linear pooling unanimity &
  normalisation, Genest (1984) continuous external Bayesianity (`logPool_external_bayesianity`),
  rational product-pooling external Bayesianity (`prodPool_external_bayesianity`),
  explicit linear-pooling counterexample (`linearPool_not_externally_bayesian`), Cooke KL
  nonnegativity (`cooke_kl_nonneg`), and AHP reciprocal 1-cocycle (`ahp_cocycle_consistent`).
- `CategoricalEcologyProofs/Finite/BlackwellMonitoring.lean` — Blackwell garbling dominance
  for monitoring channels (`monitoring_edna_degradation`, `monitoring_parallel_dominates_left`,
  `monitoring_parallel_dominates_right`) and Weitzman (1998) super-multiplicative declining
  social discounting (`weitzman_discount_supermultiplicative`).
- `CategoricalEcologyProofs/Certificate/Wave5Checkers.lean` & `CheckCertificate.lean` —
  Decidable `ℚ` certificate checkers with proved soundness theorems (`accepts_sound`) for
  all six JSON schemas exported by `CategoricalEcology.jl`.

## Building & Auditing

Always invoke `lake` from inside `proofs/` so `elan` uses `leanprover/lean4:v4.30.0`:

```bash
cd proofs
make build
make audit
make check-fixtures
```
