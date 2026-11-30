import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CategoricalEcologyProofs.Finite.OpinionPooling

Formal verification of structured expert opinion pooling (`ExpertElicitation.jl`):

* `linearPool_normalised`, `linearPool_nonneg`, `linearPool_unanimity`: linear opinion
  pooling preserves normalisation, nonnegativity, and unanimity.
* `logPool_external_bayesianity` (**Genest 1984**): continuous real-weight logarithmic
  pooling commutes identically with Bayesian likelihood updating (`pool ∘ update = update ∘ pool`).
* `prodPool_external_bayesianity`: exact field/rational integer-exponent product pooling
  commutes identically with Bayesian updating (backing `"pooling-bayesianity-certificate/1"`).
* `linearPool_not_externally_bayesian`: explicit 2-expert counterexample proving linear
  pooling fails external Bayesianity.
* `cooke_kl_nonneg`: Cooke's relative information (KL divergence) is nonnegative (`≥ 0`).
* `ahp_cocycle_consistent`: a consistent Saaty AHP reciprocal matrix `A i j = w i / w j`
  satisfies the reciprocal 1-cocycle law `A i k * A k j = A i j` and Perron eigenvector
  identity `∑ j, A i j * w j = n * w i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalEcologyProofs

open Finset

section FieldPooling

variable {E Θ K : Type} [Fintype E] [Fintype Θ]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Linear opinion pool `∑_e w_e p_e(θ)`. -/
def linearPool (p : E → Θ → K) (w : E → K) (θ : Θ) : K :=
  ∑ e : E, w e * p e θ

/-- Exact discrete Bayesian posterior update `q(θ) L(θ) / ∑_{θ'} q(θ') L(θ')`. -/
def bayesUpdate (q : Θ → K) (L : Θ → K) (θ : Θ) : K :=
  (q θ * L θ) / ∑ θ' : Θ, q θ' * L θ'

/-- Exact integer-exponent product (logarithmic) pool over any ordered field `K`. -/
def prodPool (p : E → Θ → K) (m : E → ℕ) (θ : Θ) : K :=
  (∏ e : E, p e θ ^ m e) / ∑ θ' : Θ, ∏ e : E, p e θ' ^ m e

theorem linearPool_nonneg {p : E → Θ → K} {w : E → K}
    (hp : ∀ e θ, 0 ≤ p e θ) (hw : ∀ e, 0 ≤ w e) (θ : Θ) :
    0 ≤ linearPool p w θ :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (hp e θ)

theorem linearPool_normalised {p : E → Θ → K} {w : E → K}
    (hp : ∀ e, ∑ θ : Θ, p e θ = 1) (hw : ∑ e : E, w e = 1) :
    ∑ θ : Θ, linearPool p w θ = 1 := by
  unfold linearPool
  rw [Finset.sum_comm]
  calc
    ∑ e : E, ∑ θ : Θ, w e * p e θ
        = ∑ e : E, w e * ∑ θ : Θ, p e θ :=
          Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ e : E, w e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hp e, mul_one]
    _ = 1 := hw

theorem linearPool_unanimity {p : E → Θ → K} {w : E → K} {θ : Θ} {c : K}
    (hun : ∀ e, p e θ = c) (hw : ∑ e : E, w e = 1) :
    linearPool p w θ = c := by
  unfold linearPool
  calc
    ∑ e : E, w e * p e θ = ∑ e : E, w e * c := Finset.sum_congr rfl fun e _ => by rw [hun e]
    _ = (∑ e : E, w e) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hw, one_mul]

/-- Exact field/rational external Bayesianity for integer-exponent product pooling:
updating each expert by `L` and pooling with exponents `m` equals pooling first and
updating by `L^(∑ m)`. -/
theorem prodPool_external_bayesianity [Nonempty Θ] {p : E → Θ → K} {L : Θ → K} (m : E → ℕ)
    (hp : ∀ e θ, 0 < p e θ) (hL : ∀ θ, 0 < L θ) (θ : Θ) :
    prodPool (fun e => bayesUpdate (p e) L) m θ =
      bayesUpdate (prodPool p m) (fun θ' => L θ' ^ (∑ e : E, m e)) θ := by
  have hZe_pos : ∀ e : E, 0 < ∑ θ' : Θ, p e θ' * L θ' := fun e =>
    Finset.sum_pos (fun θ' _ => mul_pos (hp e θ') (hL θ')) Finset.univ_nonempty
  have hZp_pos : 0 < ∑ θ' : Θ, ∏ e : E, p e θ' ^ m e :=
    Finset.sum_pos (fun θ' _ => Finset.prod_pos fun e _ => pow_pos (hp e θ') _) Finset.univ_nonempty
  have hNum_pos : ∀ θ' : Θ, 0 < (∏ e : E, p e θ' ^ m e) * L θ' ^ (∑ e : E, m e) := fun θ' =>
    mul_pos (Finset.prod_pos fun e _ => pow_pos (hp e θ') _) (pow_pos (hL θ') _)
  have hS_pos : 0 < ∑ θ' : Θ, (∏ e : E, p e θ' ^ m e) * L θ' ^ (∑ e : E, m e) :=
    Finset.sum_pos (fun θ' _ => hNum_pos θ') Finset.univ_nonempty
  have hC_pos : 0 < ∏ e : E, (∑ θ' : Θ, p e θ' * L θ') ^ m e :=
    Finset.prod_pos fun e _ => pow_pos (hZe_pos e) _
  have hfactor : ∀ θ' : Θ,
      (∏ e : E, bayesUpdate (p e) L θ' ^ m e) =
        ((∏ e : E, p e θ' ^ m e) * L θ' ^ (∑ e : E, m e)) /
          (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ m e) := by
    intro θ'
    calc
      ∏ e : E, bayesUpdate (p e) L θ' ^ m e
          = ∏ e : E, ((p e θ' * L θ') ^ m e / (∑ θ'' : Θ, p e θ'' * L θ'') ^ m e) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            unfold bayesUpdate
            rw [div_pow]
      _ = (∏ e : E, (p e θ' * L θ') ^ m e) /
            (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ m e) :=
            Finset.prod_div_distrib (fun e => (p e θ' * L θ') ^ m e)
              (fun e => (∑ θ'' : Θ, p e θ'' * L θ'') ^ m e)
      _ = ((∏ e : E, p e θ' ^ m e) * (∏ e : E, L θ' ^ m e)) /
            (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ m e) := by
            congr 1
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun e _ => mul_pow _ _ _
      _ = ((∏ e : E, p e θ' ^ m e) * L θ' ^ (∑ e : E, m e)) /
            (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ m e) := by
            rw [Finset.prod_pow_eq_pow_sum]
  have hC_ne : (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ m e) ≠ 0 := ne_of_gt hC_pos
  have hZp_ne : (∑ θ' : Θ, ∏ e : E, p e θ' ^ m e) ≠ 0 := ne_of_gt hZp_pos
  have hS_ne : (∑ θ' : Θ, (∏ e : E, p e θ' ^ m e) * L θ' ^ (∑ e : E, m e)) ≠ 0 :=
    ne_of_gt hS_pos
  unfold prodPool
  simp_rw [hfactor]
  unfold bayesUpdate
  rw [← Finset.sum_div]
  have hrhs_den :
      (∑ θ' : Θ, (∏ e : E, p e θ' ^ m e) / (∑ θ'' : Θ, ∏ e : E, p e θ'' ^ m e) *
        L θ' ^ (∑ e : E, m e)) =
      (∑ θ' : Θ, (∏ e : E, p e θ' ^ m e) * L θ' ^ (∑ e : E, m e)) /
        (∑ θ'' : Θ, ∏ e : E, p e θ'' ^ m e) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun θ' _ => div_mul_eq_mul_div _ _ _
  rw [hrhs_den]
  field_simp [hC_ne, hZp_ne, hS_ne]

/-- Consistent Saaty AHP reciprocal matrix `A i j = w i / w j` forms a reciprocal 1-cocycle
with Perron eigenvector `w` of eigenvalue `n`. -/
theorem ahp_cocycle_consistent {I : Type} [Fintype I] {w : I → K} (hw : ∀ i, 0 < w i) :
    let A : I → I → K := fun i j => w i / w j
    (∀ i, A i i = 1) ∧
    (∀ i j, A i j * A j i = 1) ∧
    (∀ i k j, A i k * A k j = A i j) ∧
    (∀ i, ∑ j : I, A i j * w j = (Fintype.card I : K) * w i) := by
  intro A
  have hne : ∀ i, w i ≠ 0 := fun i => ne_of_gt (hw i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; exact div_self (hne i)
  · intro i j; dsimp only [A]; field_simp [hne i, hne j]
  · intro i k j; dsimp only [A]; field_simp [hne i, hne k, hne j]
  · intro i
    calc
      ∑ j : I, (w i / w j) * w j = ∑ _j : I, w i :=
        Finset.sum_congr rfl fun j _ => div_mul_cancel₀ (w i) (hne j)
      _ = (Fintype.card I : K) * w i := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Bidirectional AHP 1-Cocycle Characterisation**: a strictly positive pairwise comparison
matrix `A` satisfies the transitive 1-cocycle law `A i k * A k j = A i j` if and only if
it is a rank-1 ratio matrix `A i j = w i / w j` for some positive priority vector `w`. -/
theorem ahp_cocycle_iff_ratio {I : Type} [Fintype I] [Nonempty I] {A : I → I → K}
    (hpos : ∀ i j, 0 < A i j) :
    (∀ i k j, A i k * A k j = A i j) ↔
      ∃ w : I → K, (∀ i, 0 < w i) ∧ ∀ i j, A i j = w i / w j := by
  constructor
  · intro hcoc
    obtain ⟨i₀⟩ := ‹Nonempty I›
    refine ⟨fun i => A i i₀, fun i => hpos i i₀, fun i j => ?_⟩
    have hne : A j i₀ ≠ 0 := ne_of_gt (hpos j i₀)
    have hmul : A i j * A j i₀ = A i i₀ := hcoc i j i₀
    exact eq_div_of_mul_eq hne hmul
  · rintro ⟨w, hw, hA⟩ i k j
    have hcons := (ahp_cocycle_consistent hw).2.2.1 i k j
    simpa [hA] using hcons

end FieldPooling

section RealLogPooling

variable {E Θ : Type} [Fintype E] [Fintype Θ]

/-- Genest (1984) continuous real-weight logarithmic opinion pool. -/
noncomputable def logPool (p : E → Θ → ℝ) (w : E → ℝ) (θ : Θ) : ℝ :=
  (∏ e : E, (p e θ) ^ (w e)) / ∑ θ' : Θ, ∏ e : E, (p e θ') ^ (w e)

/-- **Genest (1984) External Bayesianity Theorem**: continuous logarithmic opinion pooling
with weights summing to 1 commutes identically with Bayesian likelihood updating. -/
theorem logPool_external_bayesianity [Nonempty Θ] {p : E → Θ → ℝ} {w : E → ℝ} {L : Θ → ℝ}
    (hp : ∀ e θ, 0 < p e θ) (hL : ∀ θ, 0 < L θ) (hw : ∑ e : E, w e = 1) (θ : Θ) :
    logPool (fun e => bayesUpdate (p e) L) w θ = bayesUpdate (logPool p w) L θ := by
  have hZe_pos : ∀ e : E, 0 < ∑ θ' : Θ, p e θ' * L θ' := fun e =>
    Finset.sum_pos (fun θ' _ => mul_pos (hp e θ') (hL θ')) Finset.univ_nonempty
  have hZp_pos : 0 < ∑ θ' : Θ, ∏ e : E, (p e θ') ^ (w e) :=
    Finset.sum_pos (fun θ' _ => Finset.prod_pos fun e _ => Real.rpow_pos_of_pos (hp e θ') _)
      Finset.univ_nonempty
  have hS_pos : 0 < ∑ θ' : Θ, (∏ e : E, (p e θ') ^ (w e)) * L θ' :=
    Finset.sum_pos (fun θ' _ =>
      mul_pos (Finset.prod_pos fun e _ => Real.rpow_pos_of_pos (hp e θ') _) (hL θ'))
      Finset.univ_nonempty
  have hC_pos : 0 < ∏ e : E, (∑ θ' : Θ, p e θ' * L θ') ^ (w e) :=
    Finset.prod_pos fun e _ => Real.rpow_pos_of_pos (hZe_pos e) _
  have hprod_L : ∀ θ' : Θ, (∏ e : E, (L θ') ^ (w e)) = L θ' := by
    intro θ'
    have hpow : ∏ e : E, (L θ') ^ (w e) = (L θ') ^ (∑ e : E, w e) := by
      simpa using (Real.rpow_sum_of_pos (hL θ') w Finset.univ).symm
    rw [hpow, hw, Real.rpow_one]
  have hfactor : ∀ θ' : Θ,
      (∏ e : E, (bayesUpdate (p e) L θ') ^ (w e)) =
        ((∏ e : E, (p e θ') ^ (w e)) * L θ') /
          (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ (w e)) := by
    intro θ'
    calc
      ∏ e : E, (bayesUpdate (p e) L θ') ^ (w e)
          = ∏ e : E, ((p e θ' * L θ') ^ (w e) / (∑ θ'' : Θ, p e θ'' * L θ'') ^ (w e)) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            unfold bayesUpdate
            exact Real.div_rpow (le_of_lt (mul_pos (hp e θ') (hL θ')))
              (le_of_lt (hZe_pos e)) (w e)
      _ = (∏ e : E, (p e θ' * L θ') ^ (w e)) /
            (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ (w e)) :=
            Finset.prod_div_distrib (fun e => (p e θ' * L θ') ^ (w e))
              (fun e => (∑ θ'' : Θ, p e θ'' * L θ'') ^ (w e))
      _ = ((∏ e : E, (p e θ') ^ (w e)) * (∏ e : E, (L θ') ^ (w e))) /
            (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ (w e)) := by
            congr 1
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun e _ =>
              Real.mul_rpow (le_of_lt (hp e θ')) (le_of_lt (hL θ'))
      _ = ((∏ e : E, (p e θ') ^ (w e)) * L θ') /
            (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ (w e)) := by
            rw [hprod_L θ']
  have hC_ne : (∏ e : E, (∑ θ'' : Θ, p e θ'' * L θ'') ^ (w e)) ≠ 0 := ne_of_gt hC_pos
  have hZp_ne : (∑ θ' : Θ, ∏ e : E, (p e θ') ^ (w e)) ≠ 0 := ne_of_gt hZp_pos
  have hS_ne : (∑ θ' : Θ, (∏ e : E, (p e θ') ^ (w e)) * L θ') ≠ 0 := ne_of_gt hS_pos
  unfold logPool
  simp_rw [hfactor]
  unfold bayesUpdate
  rw [← Finset.sum_div]
  have hrhs_den :
      (∑ θ' : Θ, (∏ e : E, (p e θ') ^ (w e)) / (∑ θ'' : Θ, ∏ e : E, (p e θ'') ^ (w e)) * L θ') =
      (∑ θ' : Θ, (∏ e : E, (p e θ') ^ (w e)) * L θ') /
        (∑ θ'' : Θ, ∏ e : E, (p e θ'') ^ (w e)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun θ' _ => div_mul_eq_mul_div _ _ _
  rw [hrhs_den]
  field_simp [hC_ne, hZp_ne, hS_ne]

/-- Cooke's relative information (KL divergence) is nonnegative (`Gibbs' inequality`). -/
theorem cooke_kl_nonneg {p q : Θ → ℝ} (hp : ∀ θ, 0 < p θ) (hq : ∀ θ, 0 < q θ)
    (hp1 : ∑ θ : Θ, p θ = 1) (hq1 : ∑ θ : Θ, q θ = 1) :
    0 ≤ ∑ θ : Θ, p θ * Real.log (p θ / q θ) := by
  have hpt : ∀ θ : Θ, p θ - q θ ≤ p θ * Real.log (p θ / q θ) := by
    intro θ
    have hpos : 0 < q θ / p θ := div_pos (hq θ) (hp θ)
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hneg : Real.log (p θ / q θ) = -Real.log (q θ / p θ) := by
      rw [← Real.log_inv, inv_div]
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp θ))
    have hcancel : p θ * (q θ / p θ - 1) = q θ - p θ := by
      have hne : p θ ≠ 0 := ne_of_gt (hp θ)
      field_simp [hne]
    rw [hcancel] at hmul
    rw [hneg]
    linarith
  calc
    0 = (∑ θ : Θ, p θ) - (∑ θ : Θ, q θ) := by rw [hp1, hq1, sub_self]
    _ = ∑ θ : Θ, (p θ - q θ) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ θ : Θ, p θ * Real.log (p θ / q θ) := Finset.sum_le_sum fun θ _ => hpt θ

/-- Explicit counterexample showing linear opinion pooling is NOT externally Bayesian. -/
theorem linearPool_not_externally_bayesian :
    ∃ (p : Fin 2 → Fin 2 → ℚ) (w : Fin 2 → ℚ) (L : Fin 2 → ℚ),
      (∀ e θ, 0 < p e θ) ∧ (∀ e, ∑ θ, p e θ = 1) ∧
      (∀ e, 0 ≤ w e) ∧ (∑ e, w e = 1) ∧ (∀ θ, 0 < L θ) ∧
      linearPool (fun e => bayesUpdate (p e) L) w ≠ bayesUpdate (linearPool p w) L := by
  refine ⟨fun e θ => if e = θ then (1 : ℚ) / 4 else 3 / 4,
          fun _ => (1 : ℚ) / 2,
          fun θ => if θ = 0 then (2 : ℚ) else 1,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e θ; fin_cases e <;> fin_cases θ <;> norm_num
  · intro e; fin_cases e <;> norm_num [Fin.sum_univ_two]
  · intro e; norm_num
  · norm_num [Fin.sum_univ_two]
  · intro θ; fin_cases θ <;> norm_num
  · intro h
    have h0 := congrFun h 0
    norm_num [linearPool, bayesUpdate, Fin.sum_univ_two] at h0

end RealLogPooling

end CategoricalEcologyProofs
