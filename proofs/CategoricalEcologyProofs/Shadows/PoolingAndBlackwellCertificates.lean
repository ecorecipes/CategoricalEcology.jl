import CategoricalEcologyProofs.Certificate.Wave5Checkers

/-!
# SA-Pass shadow module: Soundness of Pooling Bayesianity & Blackwell Monitoring certificates

Claim `ce.cert-pooling-blackwell`, from `RawPoolingBayesianity.accepts_sound` and
`RawBlackwellMonitoring.accepts_sound`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.PoolingAndBlackwellCertificates

open Finset DecisionAnalysisProofs CategoricalEcologyProofs CategoricalEcologyProofs.Certificate

abbrev Candidate : Prop :=
  (∀ r : RawPoolingBayesianity, checkPoolingBayesianity r = true →
    ∀ j : Fin r.nStates,
      r.post j = prodPool (fun k => bayesUpdate (r.p k) r.L) r.m j ∧
      r.post j = bayesUpdate (prodPool r.p r.m) (fun θ => r.L θ ^ (∑ k : Fin r.nExperts, r.m k)) j) ∧
  (∀ r : RawBlackwellMonitoring, checkBlackwellMonitoring r = true →
    IsGarblingOf r.kCoarse r.kFine ∧
    ∀ {A : Type} [Fintype A] [Nonempty A] (u : A → Fin r.nStates → ℚ) (p : Fin r.nStates → ℚ),
      evsi u p r.kCoarse ≤ evsi u p r.kFine)

/-- Pooling certificate posterior equals update-then-pool. -/
abbrev Shadow1 : Prop :=
  ∀ r : RawPoolingBayesianity, checkPoolingBayesianity r = true →
    ∀ j : Fin r.nStates, r.post j = prodPool (fun k => bayesUpdate (r.p k) r.L) r.m j

/-- Pooling certificate posterior simultaneously equals pool-then-update by `L^(∑ m)`. -/
abbrev Shadow2 : Prop :=
  ∀ r : RawPoolingBayesianity, checkPoolingBayesianity r = true →
    ∀ j : Fin r.nStates,
      r.post j = bayesUpdate (prodPool r.p r.m) (fun θ => r.L θ ^ (∑ k : Fin r.nExperts, r.m k)) j

/-- Blackwell monitoring certificate certifies `IsGarblingOf kCoarse kFine` and universal EVSI dominance. -/
abbrev Shadow3 : Prop :=
  ∀ r : RawBlackwellMonitoring, checkBlackwellMonitoring r = true →
    IsGarblingOf r.kCoarse r.kFine ∧
    ∀ {A : Type} [Fintype A] [Nonempty A] (u : A → Fin r.nStates → ℚ) (p : Fin r.nStates → ℚ),
      evsi u p r.kCoarse ≤ evsi u p r.kFine

theorem forward1 : Candidate → Shadow1 := fun hc r h j => (hc.1 r h j).1
theorem forward2 : Candidate → Shadow2 := fun hc r h j => (hc.1 r h j).2
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨fun r h j => ⟨s1 r h j, s2 r h j⟩, s3⟩

/-- SA-Pass anchor: `Wave5Checkers.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun r h => RawPoolingBayesianity.accepts_sound r h,
   fun r h => RawBlackwellMonitoring.accepts_sound r h⟩

end CategoricalEcologyProofs.Shadows.PoolingAndBlackwellCertificates
