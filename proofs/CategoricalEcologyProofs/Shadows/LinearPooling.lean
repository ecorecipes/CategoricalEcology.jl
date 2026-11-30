import CategoricalEcologyProofs.Finite.OpinionPooling

/-!
# SA-Pass shadow module: Linear opinion pooling axioms and non-Bayesianity witness

Claim `ce.linear-pooling`, from `linearPool_nonneg`, `linearPool_normalised`,
`linearPool_unanimity`, and `linearPool_not_externally_bayesian`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.LinearPooling

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  (∀ {E Θ K : Type} [Fintype E] [Fintype Θ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : E → Θ → K) (w : E → K),
      (∀ e θ, 0 ≤ p e θ) → (∀ e, 0 ≤ w e) → ∀ θ, 0 ≤ linearPool p w θ) ∧
  (∀ {E Θ K : Type} [Fintype E] [Fintype Θ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : E → Θ → K) (w : E → K),
      (∀ e, ∑ θ : Θ, p e θ = 1) → ∑ e : E, w e = 1 → ∑ θ : Θ, linearPool p w θ = 1) ∧
  (∀ {E Θ K : Type} [Fintype E] [Fintype Θ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : E → Θ → K) (w : E → K) (θ : Θ) (c : K),
      (∀ e, p e θ = c) → ∑ e : E, w e = 1 → linearPool p w θ = c) ∧
  (∃ (p : Fin 2 → Fin 2 → ℚ) (w : Fin 2 → ℚ) (L : Fin 2 → ℚ),
      (∀ e θ, 0 < p e θ) ∧ (∀ e, ∑ θ, p e θ = 1) ∧
      (∀ e, 0 ≤ w e) ∧ (∑ e, w e = 1) ∧ (∀ θ, 0 < L θ) ∧
      linearPool (fun e => bayesUpdate (p e) L) w ≠ bayesUpdate (linearPool p w) L)

/-- Linear mixture `∑_e w_e p_e(θ)` preserves nonnegativity and normalisation. -/
abbrev Shadow1 : Prop :=
  ∀ {E Θ K : Type} [Fintype E] [Fintype Θ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : E → Θ → K) (w : E → K),
    ((∀ e θ, 0 ≤ p e θ) → (∀ e, 0 ≤ w e) → ∀ θ, 0 ≤ ∑ e : E, w e * p e θ) ∧
    ((∀ e, ∑ θ : Θ, p e θ = 1) → ∑ e : E, w e = 1 → ∑ θ : Θ, ∑ e : E, w e * p e θ = 1)

/-- Linear mixture preserves unanimous expert probabilities. -/
abbrev Shadow2 : Prop :=
  ∀ {E Θ K : Type} [Fintype E] [Fintype Θ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : E → Θ → K) (w : E → K) (θ : Θ) (c : K),
    (∀ e, p e θ = c) → ∑ e : E, w e = 1 → ∑ e : E, w e * p e θ = c

/-- Explicit 2-expert counterexample: linear pooling does NOT commute with Bayesian updating. -/
abbrev Shadow3 : Prop :=
  ∃ (p : Fin 2 → Fin 2 → ℚ) (w : Fin 2 → ℚ) (L : Fin 2 → ℚ),
    (∀ e θ, 0 < p e θ) ∧ (∀ e, ∑ θ, p e θ = 1) ∧
    (∀ e, 0 ≤ w e) ∧ (∑ e, w e = 1) ∧ (∀ θ, 0 < L θ) ∧
    linearPool (fun e => bayesUpdate (p e) L) w ≠ bayesUpdate (linearPool p w) L

theorem forward1 : Candidate → Shadow1 := by
  intro hc E Θ K _ _ _ _ _ p w
  exact ⟨hc.1 p w, hc.2.1 p w⟩

theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  refine ⟨?_, ?_, s2, s3⟩
  · intro E Θ K _ _ _ _ _ p w
    exact (s1 p w).1
  · intro E Θ K _ _ _ _ _ p w
    exact (s1 p w).2

/-- SA-Pass anchor: `OpinionPooling.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, linearPool_not_externally_bayesian⟩
  · intro E Θ K _ _ _ _ _ _ _ hp hw
    exact linearPool_nonneg hp hw
  · intro E Θ K _ _ _ _ _ _ _ hp hw
    exact linearPool_normalised hp hw
  · intro E Θ K _ _ _ _ _ _ _ _ _ hun hw
    exact linearPool_unanimity hun hw

end CategoricalEcologyProofs.Shadows.LinearPooling
