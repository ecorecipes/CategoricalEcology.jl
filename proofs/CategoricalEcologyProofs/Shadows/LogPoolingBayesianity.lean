import CategoricalEcologyProofs.Finite.OpinionPooling

/-!
# SA-Pass shadow module: Genest (1984) external Bayesianity of log & product pooling

Claim `ce.log-pooling-bayesianity`, from `logPool_external_bayesianity` and
`prodPool_external_bayesianity`. Pins both the continuous real-weight logarithmic pool
(`∑ w = 1`, updating by `L`) and the exact integer-exponent field/rational product pool
(updating by `L^(∑ m)`).
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.LogPoolingBayesianity

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  (∀ {E Θ : Type} [Fintype E] [Fintype Θ] [Nonempty Θ]
      (p : E → Θ → ℝ) (w : E → ℝ) (L : Θ → ℝ),
      (∀ e θ, 0 < p e θ) → (∀ θ, 0 < L θ) → ∑ e : E, w e = 1 →
      ∀ θ, logPool (fun e => bayesUpdate (p e) L) w θ = bayesUpdate (logPool p w) L θ) ∧
  (∀ {E Θ K : Type} [Fintype E] [Fintype Θ] [Nonempty Θ]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : E → Θ → K) (L : Θ → K) (m : E → ℕ),
      (∀ e θ, 0 < p e θ) → (∀ θ, 0 < L θ) →
      ∀ θ, prodPool (fun e => bayesUpdate (p e) L) m θ =
        bayesUpdate (prodPool p m) (fun θ' => L θ' ^ (∑ e : E, m e)) θ)

/-- Continuous real-weight Genest (1984) external Bayesianity `logPool ∘ update = update ∘ logPool`. -/
abbrev Shadow1 : Prop :=
  ∀ {E Θ : Type} [Fintype E] [Fintype Θ] [Nonempty Θ]
      (p : E → Θ → ℝ) (w : E → ℝ) (L : Θ → ℝ),
    (∀ e θ, 0 < p e θ) → (∀ θ, 0 < L θ) → ∑ e : E, w e = 1 →
    ∀ θ, logPool (fun e => bayesUpdate (p e) L) w θ = bayesUpdate (logPool p w) L θ

/-- Exact integer-exponent product pooling commutes with Bayesian updating by `L^(∑ m)`. -/
abbrev Shadow2 : Prop :=
  ∀ {E Θ K : Type} [Fintype E] [Fintype Θ] [Nonempty Θ]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (p : E → Θ → K) (L : Θ → K) (m : E → ℕ),
    (∀ e θ, 0 < p e θ) → (∀ θ, 0 < L θ) →
    ∀ θ, prodPool (fun e => bayesUpdate (p e) L) m θ =
      bayesUpdate (prodPool p m) (fun θ' => L θ' ^ (∑ e : E, m e)) θ

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2
theorem backward : Shadow1 → Shadow2 → Candidate := fun s1 s2 => ⟨s1, s2⟩

/-- SA-Pass anchor: `OpinionPooling.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun _ _ _ hp hL hw => logPool_external_bayesianity hp hL hw,
   fun _ _ m hp hL => prodPool_external_bayesianity m hp hL⟩

end CategoricalEcologyProofs.Shadows.LogPoolingBayesianity
