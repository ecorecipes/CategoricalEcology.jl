import DecisionAnalysisProofs.Finite.Garbling
import DecisionAnalysisProofs.Finite.ValueOfInformation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CategoricalEcologyProofs.Finite.BlackwellMonitoring

Bridges `DecisionAnalysisProofs` (and `FiniteKernelsProofs`) to Wave 1–3 ecological
monitoring protocols (`EcologicalMonitoring.jl`) and Weitzman declining social discounting
(`EcosystemEnergetics.jl`):

* `monitoring_garbling_refl` / `monitoring_garbling_trans`: monitoring Blackwell preorder.
* `monitoring_edna_degradation`: a 3-level eDNA protocol (`pcr ∘ avail`) is Blackwell
  dominated by the intermediate availability stage (`avail`) for every decision problem
  and prior (`EVSI(pcr ∘ avail) ≤ EVSI(avail)`).
* `monitoring_evsi_monotone`: any garbled monitoring protocol achieves no higher EVSI.
* `monitoring_parallel_dominates_left` / `monitoring_parallel_dominates_right`: combining
  two conditionally independent survey channels (e.g. visual + eDNA) weakly Blackwell-
  dominates either marginal channel alone (`monitoring_parallel_strict_witness` exhibits a
  concrete case of strict EVSI improvement when the second channel is informative).
* `weitzman_discount_supermultiplicative`: for any uncertain-rate mixture discount function
  `D(t) = ∑_k w_k r_k^t` (`w_k ≥ 0`, `∑ w_k = 1`, `r_k ≥ 0`), `D(t₁) * D(t₂) ≤ D(t₁ + t₂)`
  (Jensen / Chebyshev covariance theorem underlying declining social discount rates).
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs

open Finset DecisionAnalysisProofs

section MonitoringBlackwell

variable {A Θ Y Y' Y₁ Y₂ K : Type}
  [Fintype A] [Nonempty A] [Fintype Θ] [Fintype Y] [Fintype Y'] [Fintype Y₁] [Fintype Y₂]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Reflexivity of Blackwell dominance on ecological monitoring channels. -/
theorem monitoring_garbling_refl [DecidableEq Y] (ch : Θ → Y → K) :
    IsGarblingOf ch ch :=
  IsGarblingOf.refl ch

/-- Transitivity of Blackwell dominance across chained monitoring protocols. -/
theorem monitoring_garbling_trans {ch₃ : Θ → Y₂ → K} {ch₂ : Θ → Y₁ → K} {ch₁ : Θ → Y → K}
    (h₂ : IsGarblingOf ch₃ ch₂) (h₁ : IsGarblingOf ch₂ ch₁) :
    IsGarblingOf ch₃ ch₁ :=
  IsGarblingOf.trans h₂ h₁

/-- **3-level eDNA degradation theorem**: composing water-sample availability `avail` with
stochastic qPCR detection `pcr` can never increase EVSI over direct availability sensing. -/
theorem monitoring_edna_degradation (u : A → Θ → K) (p : Θ → K)
    (avail : Θ → Y → K) {pcr : Y → Y' → K} (hpcr : StochasticKernel pcr) :
    IsGarblingOf (garble avail pcr) avail ∧
      evsi u p (garble avail pcr) ≤ evsi u p avail := by
  refine ⟨⟨pcr, hpcr, rfl⟩, ?_⟩
  have h := valueWithInformation_garble_le u p avail hpcr
  unfold evsi
  linarith

/-- Monotonicity of EVSI under Blackwell garbling of monitoring channels. -/
theorem monitoring_evsi_monotone (u : A → Θ → K) (p : Θ → K)
    {coarse : Θ → Y' → K} {fine : Θ → Y → K} (h : IsGarblingOf coarse fine) :
    evsi u p coarse ≤ evsi u p fine := by
  obtain ⟨g, hg, rfl⟩ := h
  have hv := valueWithInformation_garble_le u p fine hg
  unfold evsi
  linarith

/-- Joint observation channel combining two conditionally independent survey methods on `Θ`. -/
def jointMonitoringChannel (ch₁ : Θ → Y₁ → K) (ch₂ : Θ → Y₂ → K) :
    Θ → (Y₁ × Y₂) → K :=
  fun θ y => ch₁ θ y.1 * ch₂ θ y.2

/-- Adding an independent second monitoring channel (`ch₂`) never reduces EVSI relative to
`ch₁` alone (projection onto `Y₁` is a deterministic garbling). -/
theorem monitoring_parallel_dominates_left [DecidableEq Y₁] (u : A → Θ → K) (p : Θ → K)
    (ch₁ : Θ → Y₁ → K) {ch₂ : Θ → Y₂ → K} (h₂ : NormalisedKernel ch₂) :
    IsGarblingOf ch₁ (jointMonitoringChannel ch₁ ch₂) ∧
      evsi u p ch₁ ≤ evsi u p (jointMonitoringChannel ch₁ ch₂) := by
  have hgarb : IsGarblingOf ch₁ (jointMonitoringChannel ch₁ ch₂) := by
    refine ⟨deterministic Prod.fst, stochasticKernel_deterministic Prod.fst, ?_⟩
    funext θ y₁
    unfold garble jointMonitoringChannel deterministic
    rw [Fintype.sum_prod_type]
    calc
      ch₁ θ y₁ = ch₁ θ y₁ * ∑ y₂ : Y₂, ch₂ θ y₂ := by rw [h₂ θ, mul_one]
      _ = ∑ y₂ : Y₂, ch₁ θ y₁ * ch₂ θ y₂ := Finset.mul_sum _ _ _
      _ = ∑ a : Y₁, ∑ b : Y₂, ch₁ θ a * ch₂ θ b * (if y₁ = a then 1 else 0) := by
            symm
            rw [Finset.sum_eq_single y₁]
            · simp
            · intro a _ ha
              simp [Ne.symm ha]
            · intro hmem
              exact absurd (Finset.mem_univ y₁) hmem
  exact ⟨hgarb, monitoring_evsi_monotone u p hgarb⟩

/-- Symmetric right-projection dominance: combining `ch₁` and `ch₂` dominates `ch₂` alone. -/
theorem monitoring_parallel_dominates_right [DecidableEq Y₂] (u : A → Θ → K) (p : Θ → K)
    {ch₁ : Θ → Y₁ → K} (h₁ : NormalisedKernel ch₁) (ch₂ : Θ → Y₂ → K) :
    IsGarblingOf ch₂ (jointMonitoringChannel ch₁ ch₂) ∧
      evsi u p ch₂ ≤ evsi u p (jointMonitoringChannel ch₁ ch₂) := by
  have hgarb : IsGarblingOf ch₂ (jointMonitoringChannel ch₁ ch₂) := by
    refine ⟨deterministic Prod.snd, stochasticKernel_deterministic Prod.snd, ?_⟩
    funext θ y₂
    unfold garble jointMonitoringChannel deterministic
    rw [Fintype.sum_prod_type_right]
    calc
      ch₂ θ y₂ = (∑ y₁ : Y₁, ch₁ θ y₁) * ch₂ θ y₂ := by rw [h₁ θ, one_mul]
      _ = ∑ y₁ : Y₁, ch₁ θ y₁ * ch₂ θ y₂ := Finset.sum_mul _ _ _
      _ = ∑ b : Y₂, ∑ a : Y₁, ch₁ θ a * ch₂ θ b * (if y₂ = b then 1 else 0) := by
            symm
            rw [Finset.sum_eq_single y₂]
            · simp
            · intro b _ hb
              simp [Ne.symm hb]
            · intro hmem
              exact absurd (Finset.mem_univ y₂) hmem
  exact ⟨hgarb, monitoring_evsi_monotone u p hgarb⟩

/-- Concrete witness that adding an informative second survey channel can strictly increase
EVSI: pairing a trivial uninformative channel `Bool → Unit` with a perfect detector
`Bool → Bool` raises EVSI strictly from `0` to `1/2` on a uniform binary matching problem. -/
theorem monitoring_parallel_strict_witness :
    let u : Bool → Bool → ℚ := fun a θ => if a = θ then 1 else 0
    let p : Bool → ℚ := fun _ => 1 / 2
    let ch₁ : Bool → Unit → ℚ := fun _ _ => 1
    let ch₂ : Bool → Bool → ℚ := deterministic id
    evsi u p ch₁ < evsi u p (jointMonitoringChannel ch₁ ch₂) := by
  intro u p ch₁ ch₂
  have h1 : evsi u p ch₁ = 0 := by
    change evsi u p constantExperiment = 0
    unfold evsi
    rw [valueWithInformation_constant, sub_self]
  have hdom : evsi u p ch₂ ≤ evsi u p (jointMonitoringChannel ch₁ ch₂) :=
    (monitoring_parallel_dominates_right u p (fun _ => by simp [ch₁]) ch₂).2
  have h2 : evsi u p ch₂ = perfectValue u p - actNowValue u p := by
    unfold evsi
    rw [valueWithInformation_identity u (fun _ => by norm_num [p])]
  have hmax_bool : ∀ f : Bool → ℚ, maxOver f = max (f true) (f false) := by
    intro f
    apply le_antisymm
    · refine maxOver_le (fun b => ?_)
      cases b
      · exact le_max_right _ _
      · exact le_max_left _ _
    · exact max_le (le_maxOver f true) (le_maxOver f false)
  have hperf : perfectValue u p = 1 := by
    unfold perfectValue
    rw [Fintype.sum_bool]
    simp [hmax_bool, u, p]
    norm_num
  have hact : actNowValue u p = 1 / 2 := by
    unfold actNowValue
    rw [hmax_bool]
    have htrue : expectedUtility u p true = 1 / 2 := by
      unfold expectedUtility
      rw [Fintype.sum_bool]
      simp [u, p]
    have hfalse : expectedUtility u p false = 1 / 2 := by
      unfold expectedUtility
      rw [Fintype.sum_bool]
      simp [u, p]
    rw [htrue, hfalse, max_self]
  have hpos : (0 : ℚ) < evsi u p ch₂ := by
    rw [h2, hperf, hact]
    norm_num
  linarith

end MonitoringBlackwell

section WeitzmanDiscounting

variable {S K : Type} [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Discrete-time certainty-equivalent Weitzman (1998) mixture discount factor
`D(t) = ∑_k w_k r_k^t`. -/
def weitzmanDiscount (w r : S → K) (t : ℕ) : K :=
  ∑ s : S, w s * r s ^ t

/-- **Weitzman (1998) Super-Multiplicativity Theorem**: under discount-rate uncertainty
(`w_s ≥ 0`, `∑ w_s = 1`, `r_s ≥ 0`), certainty-equivalent discount factors satisfy
`D(t₁) * D(t₂) ≤ D(t₁ + t₂)` (equivalent to a declining forward discount rate). -/
theorem weitzman_discount_supermultiplicative {w r : S → K}
    (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s : S, w s = 1) (hr : ∀ s, 0 ≤ r s) (t₁ t₂ : ℕ) :
    weitzmanDiscount w r t₁ * weitzmanDiscount w r t₂ ≤
      weitzmanDiscount w r (t₁ + t₂) := by
  have hcov :
      0 ≤ ∑ i : S, ∑ j : S,
            w i * w j * (r i ^ t₁ - r j ^ t₁) * (r i ^ t₂ - r j ^ t₂) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hww : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
    rcases le_total (r i) (r j) with hij | hji
    · have h1 : r i ^ t₁ - r j ^ t₁ ≤ 0 :=
        sub_nonpos.mpr (pow_le_pow_left₀ (hr i) hij t₁)
      have h2 : r i ^ t₂ - r j ^ t₂ ≤ 0 :=
        sub_nonpos.mpr (pow_le_pow_left₀ (hr i) hij t₂)
      rw [mul_assoc]
      exact mul_nonneg hww (mul_nonneg_of_nonpos_of_nonpos h1 h2)
    · have h1 : 0 ≤ r i ^ t₁ - r j ^ t₁ :=
        sub_nonneg.mpr (pow_le_pow_left₀ (hr j) hji t₁)
      have h2 : 0 ≤ r i ^ t₂ - r j ^ t₂ :=
        sub_nonneg.mpr (pow_le_pow_left₀ (hr j) hji t₂)
      rw [mul_assoc]
      exact mul_nonneg hww (mul_nonneg h1 h2)
  have hexpand :
      (∑ i : S, ∑ j : S, w i * w j * (r i ^ t₁ - r j ^ t₁) * (r i ^ t₂ - r j ^ t₂)) =
        2 * (weitzmanDiscount w r (t₁ + t₂) -
          weitzmanDiscount w r t₁ * weitzmanDiscount w r t₂) := by
    have hsplit : ∀ i j : S,
        w i * w j * (r i ^ t₁ - r j ^ t₁) * (r i ^ t₂ - r j ^ t₂) =
          (w j * (w i * r i ^ (t₁ + t₂)) + w i * (w j * r j ^ (t₁ + t₂))) -
          ((w i * r i ^ t₁) * (w j * r j ^ t₂) + (w j * r j ^ t₁) * (w i * r i ^ t₂)) := by
      intro i j
      rw [pow_add, pow_add]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ i : S, ∑ j : S, w j * (w i * r i ^ (t₁ + t₂)) =
        weitzmanDiscount w r (t₁ + t₂) := by
      calc
        ∑ i : S, ∑ j : S, w j * (w i * r i ^ (t₁ + t₂))
            = ∑ i : S, (∑ j : S, w j) * (w i * r i ^ (t₁ + t₂)) :=
              Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i : S, w i * r i ^ (t₁ + t₂) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hw1, one_mul]
        _ = weitzmanDiscount w r (t₁ + t₂) := rfl
    have hB : ∑ i : S, ∑ j : S, w i * (w j * r j ^ (t₁ + t₂)) =
        weitzmanDiscount w r (t₁ + t₂) := by
      rw [Finset.sum_comm]
      exact hA
    have hC : ∑ i : S, ∑ j : S, (w i * r i ^ t₁) * (w j * r j ^ t₂) =
        weitzmanDiscount w r t₁ * weitzmanDiscount w r t₂ := by
      unfold weitzmanDiscount
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hD : ∑ i : S, ∑ j : S, (w j * r j ^ t₁) * (w i * r i ^ t₂) =
        weitzmanDiscount w r t₁ * weitzmanDiscount w r t₂ := by
      rw [Finset.sum_comm]
      exact hC
    rw [hA, hB, hC, hD]
    ring
  linarith

end WeitzmanDiscounting

end CategoricalEcologyProofs
