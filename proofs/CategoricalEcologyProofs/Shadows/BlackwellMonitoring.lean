import CategoricalEcologyProofs.Finite.BlackwellMonitoring

/-!
# SA-Pass shadow module: Blackwell monitoring dominance & parallel survey channels

Claim `ce.blackwell-monitoring`, from `monitoring_garbling_refl`, `monitoring_garbling_trans`,
`monitoring_edna_degradation`, `monitoring_parallel_dominates_left`,
`monitoring_parallel_dominates_right`, and `monitoring_parallel_strict_witness`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.BlackwellMonitoring

open DecisionAnalysisProofs CategoricalEcologyProofs

abbrev Candidate : Prop :=
  (∀ {A Θ Y Y' K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Y] [Fintype Y']
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (avail : Θ → Y → K) (pcr : Y → Y' → K),
      StochasticKernel pcr →
      IsGarblingOf (garble avail pcr) avail ∧ evsi u p (garble avail pcr) ≤ evsi u p avail) ∧
  (∀ {A Θ Y₁ Y₂ K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Y₁] [Fintype Y₂]
      [DecidableEq Y₁] [DecidableEq Y₂] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (ch₁ : Θ → Y₁ → K) (ch₂ : Θ → Y₂ → K),
      NormalisedKernel ch₁ → NormalisedKernel ch₂ →
      IsGarblingOf ch₁ (jointMonitoringChannel ch₁ ch₂) ∧
      evsi u p ch₁ ≤ evsi u p (jointMonitoringChannel ch₁ ch₂) ∧
      IsGarblingOf ch₂ (jointMonitoringChannel ch₁ ch₂) ∧
      evsi u p ch₂ ≤ evsi u p (jointMonitoringChannel ch₁ ch₂)) ∧
  (let u : Bool → Bool → ℚ := fun a θ => if a = θ then 1 else 0
   let p : Bool → ℚ := fun _ => 1 / 2
   let ch₁ : Bool → Unit → ℚ := fun _ _ => 1
   let ch₂ : Bool → Bool → ℚ := deterministic id
   evsi u p ch₁ < evsi u p (jointMonitoringChannel ch₁ ch₂))

/-- 3-level eDNA degradation: garbling availability with stochastic qPCR never raises EVSI. -/
abbrev Shadow1 : Prop :=
  ∀ {A Θ Y Y' K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Y] [Fintype Y']
      [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (avail : Θ → Y → K) (pcr : Y → Y' → K),
    StochasticKernel pcr →
    IsGarblingOf (garble avail pcr) avail ∧ evsi u p (garble avail pcr) ≤ evsi u p avail

/-- Joint conditionally independent monitoring weakly Blackwell-dominates both marginals. -/
abbrev Shadow2 : Prop :=
  ∀ {A Θ Y₁ Y₂ K : Type} [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Y₁] [Fintype Y₂]
      [DecidableEq Y₁] [DecidableEq Y₂] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (u : A → Θ → K) (p : Θ → K) (ch₁ : Θ → Y₁ → K) (ch₂ : Θ → Y₂ → K),
    NormalisedKernel ch₁ → NormalisedKernel ch₂ →
    (IsGarblingOf ch₁ (fun θ (y : Y₁ × Y₂) => ch₁ θ y.1 * ch₂ θ y.2) ∧
     evsi u p ch₁ ≤ evsi u p (fun θ (y : Y₁ × Y₂) => ch₁ θ y.1 * ch₂ θ y.2)) ∧
    (IsGarblingOf ch₂ (fun θ (y : Y₁ × Y₂) => ch₁ θ y.1 * ch₂ θ y.2) ∧
     evsi u p ch₂ ≤ evsi u p (fun θ (y : Y₁ × Y₂) => ch₁ θ y.1 * ch₂ θ y.2))

/-- Strict improvement witness: adding an informative detector can strictly raise EVSI. -/
abbrev Shadow3 : Prop :=
  let u : Bool → Bool → ℚ := fun a θ => if a = θ then 1 else 0
  let p : Bool → ℚ := fun _ => 1 / 2
  let ch₁ : Bool → Unit → ℚ := fun _ _ => 1
  let ch₂ : Bool → Bool → ℚ := deterministic id
  evsi u p ch₁ < evsi u p (jointMonitoringChannel ch₁ ch₂)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1

theorem forward2 : Candidate → Shadow2 := by
  intro hc A Θ Y₁ Y₂ K _ _ _ _ _ _ _ _ _ _ u p ch₁ ch₂ h₁ h₂
  have h := hc.2.1 u p ch₁ ch₂ h₁ h₂
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩

theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  refine ⟨s1, ?_, s3⟩
  intro A Θ Y₁ Y₂ K _ _ _ _ _ _ _ _ _ _ u p ch₁ ch₂ h₁ h₂
  have h := s2 u p ch₁ ch₂ h₁ h₂
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- SA-Pass anchor: `BlackwellMonitoring.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, monitoring_parallel_strict_witness⟩
  · intro A Θ Y Y' K _ _ _ _ _ _ _ _ u p avail _ hpcr
    exact monitoring_edna_degradation u p avail hpcr
  · intro A Θ Y₁ Y₂ K _ _ _ _ _ _ _ _ _ _ u p ch₁ ch₂ h₁ h₂
    have hl := monitoring_parallel_dominates_left u p ch₁ h₂
    have hr := monitoring_parallel_dominates_right u p h₁ ch₂
    exact ⟨hl.1, hl.2, hr.1, hr.2⟩

end CategoricalEcologyProofs.Shadows.BlackwellMonitoring
