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
5. `Finite/EffectivePopulationSize.lean` — Monoidal cumulative variance retention
   homomorphism (`Q(xs ++ ys) = Q(xs) * Q(ys)`), exact AM-GM bottleneck upper bound
   `Q_T ≤ (1 - 1 / (ploidy * N_harm))^T`, and directional adaptive-variance quadratic form
   properties (PSD nonnegativity, quadratic scaling, Loewner monotonicity, and scalar-drift
   direction independence).
6. `Finite/BipartiteNetworks.lean` — Barber bipartite modularity null-model balance
   (identically zero row, column, and total sums), trivial single-module `Q_B = 0`, exact
   bounds `-1 ≤ Q_B ≤ 1`, mutualistic feasibility cone conic/convex closure, and binary
   NODF pairwise bounds.
7. `Finite/Wave7Categorical.lean` — Bounded evidence-grade meet-semilattice axioms with
   absorbing `:knowledge_gap`, exact rational inverse-variance pooling weight normalisation,
   convex-hull bounds `[min y_i, max y_i]`, variance contraction `V_pool ≤ v_i`, Lawvere
   barycentre contraction, exact permutation-averaged Shapley efficiency conservation, and
   multi-generation Ryman–Laikre retention sub-multiplicativity.
8. `Finite/Wave8ContestedConcepts.lean` — Conception presheaves, broken-naturality
   conceptual slippage nonnegativity and subset characterisation
   (`pairSlippage = 0 ↔ argmax U_{c₁} ⊆ argmax U_{c₂}`), zero slippage under monotone
   representational transforms, global-section iff zero-slippage equivalence
   (`global_section_iff_zero_slippage_all`), target-range upper bound and monotone
   refinement triangle inequality (`slippage_bounded_by_range`,
   `slippage_triangle_inequality`, `slippage_triangle_sup_dist`), convex stability of global
   sections (`convex_conception_preserves_global_section`), and a constructive conservation
   trolley counterexample (`strict_trolley_no_global_section`).
9. `Finite/Wave9BooleanPetri.lean` — Complementary-place Petri net P-invariant conservation
   (`petri_complementary_pinvariant`), multilinear minterm partition of unity
   (`minterm_partition_of_unity`), exact commuting functor square
   `MassAction ∘ F_Petri^minterm = BooleCube` (`mass_action_minterm_eq_boolecube`,
   `petri_mass_action_eq_boolecube`), Boolean vertex fixed-point equivalence
   (`boolecube_vertex_fixed_point_iff`), continuous trap-space face invariance
   (`trap_space_face_invariant`), constructive 1-node `NOT` cycle-vs-interior-equilibrium
   counterexample (`not_cycle_smooth_fixed_point`), and unate positive/negative sign-functor
   monotonicity (`unate_positive_partial_nonneg`, `unate_negative_partial_nonpos`).

Eleven exact rational JSON exporters pair directly with `lake exe check_certificate`:
[`export_vcg_certificate`](@ref), [`export_shapley_core_certificate`](@ref),
[`export_faith_pd_certificate`](@ref), [`export_mtt_monotonicity_certificate`](@ref),
[`export_pooling_bayesianity_certificate`](@ref),
[`export_blackwell_monitoring_certificate`](@ref),
[`export_bottleneck_ne_certificate`](@ref),
[`export_bipartite_modularity_certificate`](@ref),
[`export_provenance_pooling_certificate`](@ref),
[`export_conception_slippage_certificate`](@ref), and
[`export_boolean_petri_certificate`](@ref).
