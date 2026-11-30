import CategoricalEcologyProofs.Finite.OpinionPooling

/-!
# SA-Pass shadow module: Cooke relative information nonnegativity & AHP 1-cocycle characterisation

Claim `ce.cooke-ahp`, from `cooke_kl_nonneg`, `ahp_cocycle_consistent`, and
`ahp_cocycle_iff_ratio`. Splits the bidirectional AHP 1-cocycle equivalence into its
forward (`cocycle → ratio matrix`) and backward (`ratio matrix → cocycle + Perron`) shadows.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.CookeAndAHP

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  (∀ {Θ : Type} [Fintype Θ] (p q : Θ → ℝ),
      (∀ θ, 0 < p θ) → (∀ θ, 0 < q θ) →
      ∑ θ : Θ, p θ = 1 → ∑ θ : Θ, q θ = 1 →
      0 ≤ ∑ θ : Θ, p θ * Real.log (p θ / q θ)) ∧
  (∀ {I K : Type} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (w : I → K), (∀ i, 0 < w i) →
      let A : I → I → K := fun i j => w i / w j
      (∀ i, A i i = 1) ∧
      (∀ i j, A i j * A j i = 1) ∧
      (∀ i k j, A i k * A k j = A i j) ∧
      (∀ i, ∑ j : I, A i j * w j = (Fintype.card I : K) * w i)) ∧
  (∀ {I K : Type} [Fintype I] [Nonempty I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (A : I → I → K), (∀ i j, 0 < A i j) →
      ((∀ i k j, A i k * A k j = A i j) ↔
        ∃ w : I → K, (∀ i, 0 < w i) ∧ ∀ i j, A i j = w i / w j))

/-- Gibbs inequality: Cooke's relative information (KL divergence) is nonnegative. -/
abbrev Shadow1 : Prop :=
  ∀ {Θ : Type} [Fintype Θ] (p q : Θ → ℝ),
    (∀ θ, 0 < p θ) → (∀ θ, 0 < q θ) →
    ∑ θ : Θ, p θ = 1 → ∑ θ : Θ, q θ = 1 →
    0 ≤ ∑ θ : Θ, p θ * Real.log (p θ / q θ)

/-- Any positive priority vector `w` induces a reciprocal 1-cocycle with Perron eigenvalue `|I|`. -/
abbrev Shadow2 : Prop :=
  ∀ {I K : Type} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (w : I → K), (∀ i, 0 < w i) →
    (∀ i, w i / w i = 1) ∧
    (∀ i j, (w i / w j) * (w j / w i) = 1) ∧
    (∀ i k j, (w i / w k) * (w k / w j) = w i / w j) ∧
    (∀ i, ∑ j : I, (w i / w j) * w j = (Fintype.card I : K) * w i)

/-- Converse: every positive 1-cocycle pairwise matrix factors as `A i j = w i / w j`. -/
abbrev Shadow3 : Prop :=
  ∀ {I K : Type} [Fintype I] [Nonempty I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (A : I → I → K), (∀ i j, 0 < A i j) →
    (∀ i k j, A i k * A k j = A i j) →
      ∃ w : I → K, (∀ i, 0 < w i) ∧ ∀ i j, A i j = w i / w j

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1

theorem forward3 : Candidate → Shadow3 := by
  intro hc I K _ _ _ _ _ A hpos hcoc
  exact (hc.2.2 A hpos).mp hcoc

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  refine ⟨s1, s2, ?_⟩
  intro I K _ _ _ _ _ A hpos
  refine ⟨s3 A hpos, ?_⟩
  rintro ⟨w, hw, hA⟩ i k j
  have hcoc := (s2 w hw).2.2.1 i k j
  simpa [hA] using hcoc

/-- SA-Pass anchor: `OpinionPooling.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_⟩
  · intro Θ _ _ _ hp hq hp1 hq1
    exact cooke_kl_nonneg hp hq hp1 hq1
  · intro I K _ _ _ _ _ hw
    exact ahp_cocycle_consistent hw
  · intro I K _ _ _ _ _ _ hpos
    exact ahp_cocycle_iff_ratio hpos

end CategoricalEcologyProofs.Shadows.CookeAndAHP
