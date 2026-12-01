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
- `CategoricalEcologyProofs/Finite/EffectivePopulationSize.lean` — Monoidal cumulative
  variance retention (`cumRetention_nil`, `cumRetention_append`, `cumRetention_pos`,
  `cumRetention_le_one`, `cumRetention_mono`), exact bottleneck AM-GM bound
  (`cumRetention_le_harmonic_pow`, `cumRetention_le_harmonicNe_pow`), and directional
  adaptive variance (`adaptiveVariance_nonneg`, `adaptiveVariance_scale`,
  `adaptiveVariance_mono_loewner`, `adaptiveVariance_scalar_drift`).
- `CategoricalEcologyProofs/Finite/BipartiteNetworks.lean` — Barber null-model balance
  (`row_sum_barber_zero`, `col_sum_barber_zero`, `total_sum_barber_zero`), modularity
  properties (`barberModularity_trivial_zero`, `barberModularity_bounds`), mutualistic
  feasibility cone convexity (`feasibleCone_pos_cone`, `feasibleCone_convex`), and binary
  NODF bounds (`nodfPair_eq_zero_of_le`, `nodfPair_mem_Icc`, `nodfPair_eq_one_of_subset`).
- `CategoricalEcologyProofs/Certificate/Wave5Checkers.lean` & `CheckCertificate.lean` —
  Decidable `ℚ` certificate checkers with proved soundness theorems (`accepts_sound`) for
  all eight JSON schemas exported by `CategoricalEcology.jl` (16 fixtures: 8 valid, 8
  tampered).
- `CategoricalEcologyProofs/Shadows/*.lean` & `shadows.json` — Thirteen ShadowBench SA-PASS
  ([arXiv:2608.29270v1](https://arxiv.org/html/2608.29270v1)) semantic-alignment shadow
  modules (43 atomic shadows, 69 verified Forward/Backward/Anchor declarations).

## Building & Auditing

Always invoke `lake` from inside `proofs/` so `elan` uses `leanprover/lean4:v4.30.0`:

```bash
cd proofs
make build
make audit
make shadows
make check-fixtures
```
