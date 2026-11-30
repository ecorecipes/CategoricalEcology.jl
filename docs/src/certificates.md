```@meta
CurrentModule = CategoricalEcology
```

# Lean 4 Proofs & Machine-Checked Certificates

`CategoricalEcology.jl/proofs/` formalises core Wave 1–3 theorems in Lean 4.30 (zero
`sorry`, zero `native_decide`, zero `aesop`, audited in `proofs/Audit.lean` to depend only
on `[propext, Classical.choice, Quot.sound]`):

1. `Finite/FaithPD.lean` — Faith's Phylogenetic Diversity is a normalised, monotone,
   submodular, subadditive polymatroid rank function.
2. `Finite/TropicalMTT.lean` — Anisotropic tropical MTT Bellman–Ford relaxation is monotone
   in edge travel times (fuel-break delay monotonicity), antitone in ignition sets, and
   satisfies asymmetric Lawvere metric axioms.
3. `Finite/OpinionPooling.lean` — Linear pooling preserves unanimity and normalisation but
   fails external Bayesianity (explicit counterexample), whereas logarithmic pooling obeys
   Genest's (1984) exact external Bayesianity; Cooke KL divergence is non-negative and
   consistent AHP matrices form a reciprocal 1-cocycle.
4. `Finite/BlackwellMonitoring.lean` — Bridges `FiniteKernelsProofs` and
   `DecisionAnalysisProofs` to prove Blackwell garbling dominance for monitoring protocols
   (including 3-level eDNA degradation and parallel-sensor dominance) and Weitzman
   declining-discount super-multiplicativity.

Six exact rational JSON exporters pair directly with `lake exe check_certificate`:
[`export_vcg_certificate`](@ref), [`export_shapley_core_certificate`](@ref),
[`export_faith_pd_certificate`](@ref), [`export_mtt_monotonicity_certificate`](@ref),
[`export_pooling_bayesianity_certificate`](@ref), and
[`export_blackwell_monitoring_certificate`](@ref).
