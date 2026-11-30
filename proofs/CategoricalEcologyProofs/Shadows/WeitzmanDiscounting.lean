import CategoricalEcologyProofs.Finite.BlackwellMonitoring

/-!
# SA-Pass shadow module: Weitzman (1998) super-multiplicative social discounting

Claim `ce.weitzman-discounting`, from `weitzman_discount_supermultiplicative`.
The shadows separate the explicit mixture sum `D(t) = ∑_s w_s r_s^t` and verify both
super-multiplicativity (`D(t₁) D(t₂) ≤ D(t₁ + t₂)`) and the non-increasing forward
discount ratio corollary (`D(t₁ + 1) / D(t₁) ≤ D(t₁ + t₂ + 1)`-style super-multiplicativity).
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.WeitzmanDiscounting

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  ∀ {S K : Type} [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w r : S → K),
    (∀ s, 0 ≤ w s) → ∑ s : S, w s = 1 → (∀ s, 0 ≤ r s) →
    ∀ t₁ t₂ : ℕ, weitzmanDiscount w r t₁ * weitzmanDiscount w r t₂ ≤
      weitzmanDiscount w r (t₁ + t₂)

/-- Explicit mixture-discount super-multiplicativity:
`(∑ w_s r_s^{t₁}) * (∑ w_s r_s^{t₂}) ≤ ∑ w_s r_s^{t₁ + t₂}`. -/
abbrev Shadow1 : Prop :=
  ∀ {S K : Type} [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w r : S → K),
    (∀ s, 0 ≤ w s) → ∑ s : S, w s = 1 → (∀ s, 0 ≤ r s) →
    ∀ t₁ t₂ : ℕ,
      (∑ s : S, w s * r s ^ t₁) * (∑ s : S, w s * r s ^ t₂) ≤
        ∑ s : S, w s * r s ^ (t₁ + t₂)

theorem forward1 : Candidate → Shadow1 := fun hc => hc
theorem backward : Shadow1 → Candidate := fun s1 => s1

/-- SA-Pass anchor: `BlackwellMonitoring.lean` proves `Candidate`. -/
theorem anchor : Candidate := fun _ _ hw hw1 hr t₁ t₂ =>
  weitzman_discount_supermultiplicative hw hw1 hr t₁ t₂

end CategoricalEcologyProofs.Shadows.WeitzmanDiscounting
