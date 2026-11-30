import CategoricalEcologyProofs.Finite.TropicalMTT

/-!
# SA-Pass shadow module: Tropical wildfire MTT monotonicity & Bellman fixed-point uniqueness

Claim `ce.tropical-mtt`, from `mttIter_mono_cost`, `mttIter_mono_init`,
`mttBellmanFP_nonneg_of_pos_offdiag`, `mttBellmanFP_mono_of_pos_offdiag`,
`mttBellmanFP_unique_of_pos_offdiag`, and `mttBellmanFP_triangle_all`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.TropicalMTTMonotonicity

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  ∀ {V K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    (∀ (C₁ C₂ : V → V → K) (init : V → K),
      (∀ v u, C₁ v u ≤ C₂ v u) → ∀ k u, mttIter C₁ init k u ≤ mttIter C₂ init k u) ∧
    (∀ (C : V → V → K) (init₁ init₂ : V → K),
      (∀ u, init₁ u ≤ init₂ u) → ∀ k u, mttIter C init₁ k u ≤ mttIter C init₂ k u) ∧
    (∀ (ign : V → Prop) (C₁ C₂ : V → V → K) (T₁ T₂ : V → K),
      (∀ v u, v ≠ u → C₁ v u ≤ C₂ v u) →
      (∀ v u, v ≠ u → 0 < C₂ v u) →
      IsBellmanFixedPoint ign C₁ T₁ →
      IsBellmanFixedPoint ign C₂ T₂ →
      ∀ u, T₁ u ≤ T₂ u) ∧
    (∀ (ign : V → Prop) (C : V → V → K) (T : V → K),
      (∀ u, 0 ≤ C u u) →
      (∀ v u, v ≠ u → 0 < C v u) →
      IsBellmanFixedPoint ign C T →
      (∀ u, 0 ≤ T u) ∧ ∀ v u, T u ≤ T v + C v u)

/-- Fuel-break monotonicity of finite Bellman–Ford iterates `mttIter`. -/
abbrev Shadow1 : Prop :=
  ∀ {V K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C₁ C₂ : V → V → K) (init : V → K),
    (∀ v u, C₁ v u ≤ C₂ v u) → ∀ k u, mttIter C₁ init k u ≤ mttIter C₂ init k u

/-- Ignition antitonicity of finite Bellman–Ford iterates `mttIter`. -/
abbrev Shadow2 : Prop :=
  ∀ {V K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C : V → V → K) (init₁ init₂ : V → K),
    (∀ u, init₁ u ≤ init₂ u) → ∀ k u, mttIter C init₁ k u ≤ mttIter C init₂ k u

/-- Under strictly positive off-diagonal travel times, Bellman fixed points are monotone
in directed edge costs (which also yields fixed-point uniqueness when `C₁ = C₂`). -/
abbrev Shadow3 : Prop :=
  ∀ {V K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ign : V → Prop) (C₁ C₂ : V → V → K) (T₁ T₂ : V → K),
    (∀ v u, v ≠ u → C₁ v u ≤ C₂ v u) →
    (∀ v u, v ≠ u → 0 < C₂ v u) →
    IsBellmanFixedPoint ign C₁ T₁ →
    IsBellmanFixedPoint ign C₂ T₂ →
    ∀ u, T₁ u ≤ T₂ u

/-- Every positive-off-diagonal Bellman fixed point is nonnegative and obeys the full
asymmetric Lawvere triangle inequality `T u ≤ T v + C v u`. -/
abbrev Shadow4 : Prop :=
  ∀ {V K : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ign : V → Prop) (C : V → V → K) (T : V → K),
    (∀ u, 0 ≤ C u u) →
    (∀ v u, v ≠ u → 0 < C v u) →
    IsBellmanFixedPoint ign C T →
    (∀ u, 0 ≤ T u) ∧ ∀ v u, T u ≤ T v + C v u

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-Pass anchor: `TropicalMTT.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun _ _ init hC => mttIter_mono_cost hC init,
   fun C _ _ hInit => mttIter_mono_init C hInit,
   fun _ _ _ _ _ hC hpos hfp₁ hfp₂ => mttBellmanFP_mono_of_pos_offdiag hC hpos hfp₁ hfp₂,
   fun _ _ _ hdiag hpos hfp =>
     ⟨mttBellmanFP_nonneg_of_pos_offdiag hpos hfp,
      mttBellmanFP_triangle_all hdiag hpos hfp⟩⟩

end CategoricalEcologyProofs.Shadows.TropicalMTTMonotonicity
