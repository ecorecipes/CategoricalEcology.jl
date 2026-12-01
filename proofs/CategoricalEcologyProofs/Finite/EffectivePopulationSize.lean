import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CategoricalEcologyProofs.Finite.EffectivePopulationSize

Formal verification of temporal bottleneck variance retention and directional adaptive
variance (`EffectivePopulationSize.jl`, `CategoricalEcology.BottleneckRetentionMonoid`,
`CategoricalEcology.DirectionalAdaptiveFunctor`):

* `cumRetention_nil` and `cumRetention_append`: `cumRetention` is a monoidal homomorphism
  from per-generation `N_e` sequences to exact cumulative neutral variance retention
  `Q_T = ∏_t (1 - 1 / (ploidy * N_e(t)))`.
* `cumRetention_pos`, `cumRetention_le_one`, `cumRetention_mono`: exact bounds `(0, 1]` and
  pointwise monotonicity whenever `ploidy ≥ 1` and every `N_e(t) > 1 / ploidy`.
* `cumRetention_le_harmonic_pow` and `cumRetention_le_harmonicNe_pow`: **Exact Bottleneck
  AM-GM / Jensen Inequality** proving
  `Q_T ≤ (1 - 1 / (ploidy * N_harm))^T`, equivalent to `N_e^(T),exact ≤ N_e^(T),harmonic`.
* `cumRetentionRat_le_harmonicNe_pow`: exact `ℚ` lift backing `"bottleneck-ne-bound/1"`.
* `adaptiveVariance_nonneg`, `adaptiveVariance_scale`, `adaptiveVariance_mono_loewner`,
  `adaptiveVariance_scalar_drift`, `adaptiveVariance_scalar_drift_ratio`: directional
  adaptive variance `A(E) = βᵀ G β` quadratic-form properties, Loewner monotonicity under
  drift shrinkage `G' ⪯ G`, and direction-independent retention ratio under scalar drift
  `G' = r G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalEcologyProofs

open Finset

section BottleneckRetention

/-- Exact cumulative neutral genetic variance retention over a per-generation effective size
sequence `nes` under ploidy `ploidy`: `Q_T = ∏_t (1 - 1 / (ploidy * N_e(t)))`. -/
noncomputable def cumRetention (ploidy : ℕ) (nes : List ℝ) : ℝ :=
  (nes.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod

/-- Classical harmonic mean of a per-generation effective size sequence `nes`:
`N_harm = T / ∑_t (1 / N_e(t))`. -/
noncomputable def harmonicNe (nes : List ℝ) : ℝ :=
  (nes.length : ℝ) / (nes.map fun n => 1 / n).sum

/-- Exact rational cumulative variance retention over `ℚ` (backing JSON certificates). -/
def cumRetentionRat (ploidy : ℕ) (nes : List ℚ) : ℚ :=
  (nes.map fun n => 1 - 1 / ((ploidy : ℚ) * n)).prod

/-- Exact rational harmonic mean effective population size over `ℚ`. -/
def harmonicNeRat (nes : List ℚ) : ℚ :=
  (nes.length : ℚ) / (nes.map fun n => 1 / n).sum

private lemma stepRetention_pos {ploidy : ℕ} {n : ℝ} (hp : 1 ≤ ploidy)
    (hn : (1 : ℝ) / (ploidy : ℝ) < n) :
    0 < 1 - 1 / ((ploidy : ℝ) * n) := by
  have hp_pos : (0 : ℝ) < (ploidy : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have h1 : (1 : ℝ) < (ploidy : ℝ) * n := by
    have := mul_lt_mul_of_pos_left hn hp_pos
    rwa [mul_one_div_cancel (ne_of_gt hp_pos)] at this
  have hlt : 1 / ((ploidy : ℝ) * n) < 1 := by
    rw [div_lt_one (lt_trans zero_lt_one h1)]
    exact h1
  linarith

private lemma stepRetention_le_one {ploidy : ℕ} {n : ℝ} (hp : 1 ≤ ploidy)
    (hn : (1 : ℝ) / (ploidy : ℝ) < n) :
    1 - 1 / ((ploidy : ℝ) * n) ≤ 1 := by
  have hp_pos : (0 : ℝ) < (ploidy : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hn_pos : 0 < n := lt_trans (div_pos zero_lt_one hp_pos) hn
  have hdiv_nonneg : 0 ≤ 1 / ((ploidy : ℝ) * n) := by positivity
  linarith

/-- Monoidal identity: zero generations retain 100% of genetic variance (`Q([]) = 1`). -/
theorem cumRetention_nil (ploidy : ℕ) : cumRetention ploidy [] = 1 := by
  simp [cumRetention]

/-- Monoidal homomorphism law: concatenating two bottleneck trajectories multiplies their
cumulative variance retentions (`Q(xs ++ ys) = Q(xs) * Q(ys)`). -/
theorem cumRetention_append (ploidy : ℕ) (xs ys : List ℝ) :
    cumRetention ploidy (xs ++ ys) = cumRetention ploidy xs * cumRetention ploidy ys := by
  simp [cumRetention, List.map_append, List.prod_append]

/-- Strictly positive cumulative variance retention whenever `ploidy ≥ 1` and every
per-generation `N_e > 1 / ploidy`. -/
theorem cumRetention_pos {ploidy : ℕ} {nes : List ℝ} (hp : 1 ≤ ploidy)
    (hnes : ∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) :
    0 < cumRetention ploidy nes := by
  unfold cumRetention
  refine List.prod_pos ?_
  intro y hy
  rcases List.mem_map.mp hy with ⟨n, hn, rfl⟩
  exact stepRetention_pos hp (hnes n hn)

/-- Cumulative variance retention never exceeds `1` whenever `ploidy ≥ 1` and every
per-generation `N_e > 1 / ploidy`. -/
theorem cumRetention_le_one {ploidy : ℕ} {nes : List ℝ} (hp : 1 ≤ ploidy)
    (hnes : ∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) :
    cumRetention ploidy nes ≤ 1 := by
  induction nes with
  | nil => simp [cumRetention]
  | cons x xs ih =>
    have hx : (1 : ℝ) / (ploidy : ℝ) < x := hnes x (by simp)
    have hxs : ∀ n ∈ xs, (1 : ℝ) / (ploidy : ℝ) < n := fun n hn => hnes n (by simp [hn])
    have hstep_pos : 0 < 1 - 1 / ((ploidy : ℝ) * x) := stepRetention_pos hp hx
    have hstep_le : 1 - 1 / ((ploidy : ℝ) * x) ≤ 1 := stepRetention_le_one hp hx
    have htail_pos : 0 < cumRetention ploidy xs := cumRetention_pos hp hxs
    have htail_le : cumRetention ploidy xs ≤ 1 := ih hxs
    have hcons : cumRetention ploidy (x :: xs) =
        (1 - 1 / ((ploidy : ℝ) * x)) * cumRetention ploidy xs := by
      simp [cumRetention]
    rw [hcons]
    calc
      (1 - 1 / ((ploidy : ℝ) * x)) * cumRetention ploidy xs
          ≤ 1 * 1 := mul_le_mul hstep_le htail_le (le_of_lt htail_pos) zero_le_one
      _ = 1 := mul_one 1

/-- Pointwise monotonicity: raising any generation's effective size weakly increases
cumulative genetic variance retention. -/
theorem cumRetention_mono {ploidy : ℕ} {xs ys : List ℝ} (hp : 1 ≤ ploidy)
    (hx : ∀ x ∈ xs, (1 : ℝ) / (ploidy : ℝ) < x)
    (hle : List.Forall₂ (· ≤ ·) xs ys) :
    cumRetention ploidy xs ≤ cumRetention ploidy ys := by
  have hp_pos : (0 : ℝ) < (ploidy : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  induction hle with
  | nil => simp [cumRetention]
  | @cons a b xs' ys' hab hrest ih =>
    have ha : (1 : ℝ) / (ploidy : ℝ) < a := hx a (by simp)
    have hxs' : ∀ x ∈ xs', (1 : ℝ) / (ploidy : ℝ) < x := fun x hmem => hx x (by simp [hmem])
    have ha_pos : 0 < a := lt_trans (div_pos zero_lt_one hp_pos) ha
    have hstep_a_pos : 0 < 1 - 1 / ((ploidy : ℝ) * a) := stepRetention_pos hp ha
    have hstep_le : 1 - 1 / ((ploidy : ℝ) * a) ≤ 1 - 1 / ((ploidy : ℝ) * b) := by
      have hpa : 0 < (ploidy : ℝ) * a := mul_pos hp_pos ha_pos
      have hpb : (ploidy : ℝ) * a ≤ (ploidy : ℝ) * b :=
        mul_le_mul_of_nonneg_left hab (le_of_lt hp_pos)
      have hdiv : 1 / ((ploidy : ℝ) * b) ≤ 1 / ((ploidy : ℝ) * a) :=
        one_div_le_one_div_of_le hpa hpb
      linarith
    have htail_pos : 0 < cumRetention ploidy xs' := cumRetention_pos hp hxs'
    have htail_le : cumRetention ploidy xs' ≤ cumRetention ploidy ys' := ih hxs'
    have hcons_x : cumRetention ploidy (a :: xs') =
        (1 - 1 / ((ploidy : ℝ) * a)) * cumRetention ploidy xs' := by simp [cumRetention]
    have hcons_y : cumRetention ploidy (b :: ys') =
        (1 - 1 / ((ploidy : ℝ) * b)) * cumRetention ploidy ys' := by simp [cumRetention]
    rw [hcons_x, hcons_y]
    exact mul_le_mul hstep_le htail_le (le_of_lt htail_pos) (le_trans (le_of_lt hstep_a_pos) hstep_le)

/-- **Exact Bottleneck AM-GM / Jensen Inequality**:
For any non-empty trajectory `nes` of length `T` with `ploidy ≥ 1` and `N_e(t) > 1 / ploidy`,
exact cumulative retention `Q_T` is bounded above by the constant-harmonic-mean retention
`(1 - (∑_t 1 / (ploidy * N_e(t))) / T) ^ T`, proving `N_e^(T),exact ≤ N_e^(T),harmonic`. -/
theorem cumRetention_le_harmonic_pow {ploidy : ℕ} {nes : List ℝ}
    (hp : 1 ≤ ploidy) (hne : nes ≠ [])
    (hnes : ∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) :
    cumRetention ploidy nes ≤
      (1 - (nes.map fun n => 1 / ((ploidy : ℝ) * n)).sum / (nes.length : ℝ)) ^ nes.length := by
  let T : ℕ := nes.length
  have hT_pos_nat : 0 < T := List.length_pos_iff.mpr hne
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos_nat
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  let z : Fin T → ℝ := fun i => 1 - 1 / ((ploidy : ℝ) * nes[i.val])
  have hz_pos : ∀ i : Fin T, 0 < z i := fun i =>
    stepRetention_pos hp (hnes nes[i.val] (List.getElem_mem i.isLt))
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin T)), 0 ≤ z i := fun i _ => le_of_lt (hz_pos i)
  have hprod_eq : cumRetention ploidy nes = ∏ i : Fin T, z i := by
    unfold cumRetention
    rw [← Fin.prod_ofFn]
    congr 1
    refine List.ext_getElem (by simp [T]) fun i h1 h2 => ?_
    simp [z]
  have hsum_inv_eq :
      (nes.map fun n => 1 / ((ploidy : ℝ) * n)).sum =
        ∑ i : Fin T, 1 / ((ploidy : ℝ) * nes[i.val]) := by
    rw [← Fin.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp [T]) fun i h1 h2 => ?_
    simp
  have hsum_z : (∑ i : Fin T, z i) / (T : ℝ) =
      1 - (nes.map fun n => 1 / ((ploidy : ℝ) * n)).sum / (T : ℝ) := by
    rw [hsum_inv_eq]
    have hsplit : ∑ i : Fin T, z i = (T : ℝ) - ∑ i : Fin T, 1 / ((ploidy : ℝ) * nes[i.val]) := by
      simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hsplit, sub_div, div_self hT_ne]
  have hw_sum : (∑ _i ∈ (Finset.univ : Finset (Fin T)), (1 : ℝ)) = (T : ℝ) := by
    simp
  have hamgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin T))
    (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one) (by rw [hw_sum]; exact hT_pos) hz_nonneg
  simp only [Real.rpow_one, one_mul, hw_sum] at hamgm
  have hprod_nonneg : 0 ≤ ∏ i : Fin T, z i := Finset.prod_nonneg fun i _ => le_of_lt (hz_pos i)
  have hlhs_nonneg : 0 ≤ (∏ i : Fin T, z i) ^ (T : ℝ)⁻¹ := Real.rpow_nonneg hprod_nonneg _
  have hpow := pow_le_pow_left₀ hlhs_nonneg hamgm T
  have hcancel : ((∏ i : Fin T, z i) ^ (T : ℝ)⁻¹) ^ T = ∏ i : Fin T, z i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hT_ne, Real.rpow_one]
  rw [hcancel, ← hprod_eq, hsum_z] at hpow
  exact hpow

/-- The classical harmonic mean of positive per-generation effective sizes is strictly positive. -/
theorem harmonicNe_pos {nes : List ℝ} (hne : nes ≠ []) (hpos : ∀ n ∈ nes, 0 < n) :
    0 < harmonicNe nes := by
  unfold harmonicNe
  have hT_pos : (0 : ℝ) < (nes.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hsum_pos : 0 < (nes.map fun n => 1 / n).sum := by
    cases nes with
    | nil => exact absurd rfl hne
    | cons x xs =>
      simp only [List.map_cons, List.sum_cons]
      have hx : 0 < 1 / x := one_div_pos.mpr (hpos x (by simp))
      have hxs : 0 ≤ (xs.map fun n => 1 / n).sum := by
        refine List.sum_nonneg ?_
        intro y hy
        rcases List.mem_map.mp hy with ⟨n, hn, rfl⟩
        exact le_of_lt (one_div_pos.mpr (hpos n (by simp [hn])))
      linarith
  exact div_pos hT_pos hsum_pos

/-- Equivalent harmonic-`N_e` formulation of the bottleneck AM-GM bound:
`cumRetention p nes ≤ (1 - 1 / (p * harmonicNe nes)) ^ nes.length`. -/
theorem cumRetention_le_harmonicNe_pow {ploidy : ℕ} {nes : List ℝ}
    (hp : 1 ≤ ploidy) (hne : nes ≠ [])
    (hnes : ∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) :
    cumRetention ploidy nes ≤
      (1 - 1 / ((ploidy : ℝ) * harmonicNe nes)) ^ nes.length := by
  have hp_pos : (0 : ℝ) < (ploidy : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hp_ne : (ploidy : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hT_pos : (0 : ℝ) < (nes.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hT_ne : (nes.length : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hmap_factor :
      ∀ ls : List ℝ,
        (ls.map fun n => 1 / ((ploidy : ℝ) * n)).sum =
          (1 / (ploidy : ℝ)) * (ls.map fun n => 1 / n).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [mul_add]
      congr 1
      field_simp [hp_ne]
  have hterm :
      1 / ((ploidy : ℝ) * harmonicNe nes) =
        (nes.map fun n => 1 / ((ploidy : ℝ) * n)).sum / (nes.length : ℝ) := by
    unfold harmonicNe
    rw [hmap_factor nes]
    have hpos : ∀ n ∈ nes, 0 < n := fun n hn => lt_trans (div_pos zero_lt_one hp_pos) (hnes n hn)
    have hharm_pos : 0 < (nes.length : ℝ) / (nes.map fun n => 1 / n).sum := harmonicNe_pos hne hpos
    have hsum_ne : (nes.map fun n => 1 / n).sum ≠ 0 := by
      intro hz
      rw [hz, div_zero] at hharm_pos
      exact lt_irrefl 0 hharm_pos
    field_simp [hp_ne, hT_ne, hsum_ne]
  rw [hterm]
  exact cumRetention_le_harmonic_pow hp hne hnes

private lemma cast_cumRetentionRat (ploidy : ℕ) (nes : List ℚ) :
    ((cumRetentionRat ploidy nes : ℚ) : ℝ) =
      cumRetention ploidy (nes.map fun q : ℚ => (q : ℝ)) := by
  induction nes with
  | nil => simp [cumRetentionRat, cumRetention]
  | cons x xs ih =>
    simp only [cumRetentionRat, cumRetention, List.map_cons, List.prod_cons,
      Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] at ih ⊢
    rw [ih]

private lemma cast_harmonicNeRat (nes : List ℚ) :
    ((harmonicNeRat nes : ℚ) : ℝ) =
      harmonicNe (nes.map fun q : ℚ => (q : ℝ)) := by
  unfold harmonicNeRat harmonicNe
  have hsum : (((nes.map fun n => (1 : ℚ) / n).sum : ℚ) : ℝ) =
      ((nes.map fun q : ℚ => (q : ℝ)).map fun n => (1 : ℝ) / n).sum := by
    induction nes with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_div, Rat.cast_one] at ih ⊢
      rw [ih]
  rw [Rat.cast_div, Rat.cast_natCast, List.length_map, hsum]

private lemma cast_gt_inv_ploidy {ploidy : ℕ} {nes : List ℚ}
    (hnes : ∀ n ∈ nes, (1 : ℚ) / (ploidy : ℚ) < n) :
    ∀ x ∈ (nes.map fun q : ℚ => (q : ℝ)), (1 : ℝ) / (ploidy : ℝ) < x := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
  have hq' := hnes q hq
  have hcast : (((1 : ℚ) / (ploidy : ℚ) : ℚ) : ℝ) < (q : ℝ) := Rat.cast_lt.mpr hq'
  simpa using hcast

/-- Exact rational lift of `cumRetention_pos`. -/
theorem cumRetentionRat_pos {ploidy : ℕ} {nes : List ℚ} (hp : 1 ≤ ploidy)
    (hnes : ∀ n ∈ nes, (1 : ℚ) / (ploidy : ℚ) < n) :
    0 < cumRetentionRat ploidy nes := by
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, cast_cumRetentionRat]
  exact cumRetention_pos hp (cast_gt_inv_ploidy hnes)

/-- Exact rational lift of `cumRetention_le_one`. -/
theorem cumRetentionRat_le_one {ploidy : ℕ} {nes : List ℚ} (hp : 1 ≤ ploidy)
    (hnes : ∀ n ∈ nes, (1 : ℚ) / (ploidy : ℚ) < n) :
    cumRetentionRat ploidy nes ≤ 1 := by
  rw [← Rat.cast_le (K := ℝ), Rat.cast_one, cast_cumRetentionRat]
  exact cumRetention_le_one hp (cast_gt_inv_ploidy hnes)

/-- Exact rational lift of `harmonicNe_pos`. -/
theorem harmonicNeRat_pos {ploidy : ℕ} {nes : List ℚ} (hp : 1 ≤ ploidy) (hne : nes ≠ [])
    (hnes : ∀ n ∈ nes, (1 : ℚ) / (ploidy : ℚ) < n) :
    0 < harmonicNeRat nes := by
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, cast_harmonicNeRat]
  have hp_pos : (0 : ℝ) < (ploidy : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  exact harmonicNe_pos (by simp [hne]) fun x hx =>
    lt_trans (div_pos zero_lt_one hp_pos) (cast_gt_inv_ploidy hnes x hx)

/-- Exact rational lift of the bottleneck AM-GM inequality backing `"bottleneck-ne-bound/1"`. -/
theorem cumRetentionRat_le_harmonicNe_pow {ploidy : ℕ} {nes : List ℚ}
    (hp : 1 ≤ ploidy) (hne : nes ≠ [])
    (hnes : ∀ n ∈ nes, (1 : ℚ) / (ploidy : ℚ) < n) :
    cumRetentionRat ploidy nes ≤
      (1 - 1 / ((ploidy : ℚ) * harmonicNeRat nes)) ^ nes.length := by
  rw [← Rat.cast_le (K := ℝ), cast_cumRetentionRat]
  have hcast_rhs :
      (((1 - 1 / ((ploidy : ℚ) * harmonicNeRat nes)) ^ nes.length : ℚ) : ℝ) =
        (1 - 1 / ((ploidy : ℝ) * harmonicNe (nes.map fun q : ℚ => (q : ℝ)))) ^
          (nes.map fun q : ℚ => (q : ℝ)).length := by
    rw [Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_one,
      Rat.cast_mul, Rat.cast_natCast, cast_harmonicNeRat, List.length_map]
  rw [hcast_rhs]
  exact cumRetention_le_harmonicNe_pow hp (by simp [hne]) (cast_gt_inv_ploidy hnes)

end BottleneckRetention

section AdaptiveVariance

variable {I : Type} [Fintype I]

/-- Directional adaptive genetic variance along phenotypic selection gradient `β`:
`A(G, β) = βᵀ G β = ∑_i ∑_j β_i G_{ij} β_j`. -/
def adaptiveVariance (G : I → I → ℝ) (β : I → ℝ) : ℝ :=
  ∑ i : I, ∑ j : I, β i * G i j * β j

/-- Positive-semidefiniteness of an additive genetic covariance matrix `G` in quadratic-form
terms (`∀ β, 0 ≤ βᵀ G β`). -/
def IsPSD (G : I → I → ℝ) : Prop :=
  ∀ β : I → ℝ, 0 ≤ adaptiveVariance G β

/-- Directional adaptive variance is nonnegative for any PSD covariance matrix `G`. -/
theorem adaptiveVariance_nonneg {G : I → I → ℝ} (hG : IsPSD G) (β : I → ℝ) :
    0 ≤ adaptiveVariance G β :=
  hG β

/-- Quadratic scaling of directional adaptive variance under rescaling of the selection
gradient (`A(G, c β) = c² A(G, β)`). -/
theorem adaptiveVariance_scale (G : I → I → ℝ) (β : I → ℝ) (c : ℝ) :
    adaptiveVariance G (fun i => c * β i) = c ^ 2 * adaptiveVariance G β := by
  unfold adaptiveVariance
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Loewner-order monotonicity: if post-drift covariance `G'` satisfies `G' ⪯ G` (i.e.
`G - G'` is PSD), then directional adaptive variance weakly decreases along every
selection direction `β`. -/
theorem adaptiveVariance_mono_loewner {G G' : I → I → ℝ}
    (hL : IsPSD fun i j => G i j - G' i j) (β : I → ℝ) :
    adaptiveVariance G' β ≤ adaptiveVariance G β := by
  have hdiff_nonneg : 0 ≤ adaptiveVariance (fun i j => G i j - G' i j) β := hL β
  have hdiff_eq :
      adaptiveVariance (fun i j => G i j - G' i j) β =
        adaptiveVariance G β - adaptiveVariance G' β := by
    unfold adaptiveVariance
    have hpt : ∀ i j : I, β i * (G i j - G' i j) * β j =
        β i * G i j * β j - β i * G' i j * β j := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib]
  linarith

/-- Scalar drift shrinkage `G' = r G` multiplies directional adaptive variance by `r` in
every selection direction `β`. -/
theorem adaptiveVariance_scalar_drift (G : I → I → ℝ) (β : I → ℝ) (r : ℝ) :
    adaptiveVariance (fun i j => r * G i j) β = r * adaptiveVariance G β := by
  unfold adaptiveVariance
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Corollary: under isotropic scalar covariance shrinkage `G' = r G`, the directional
adaptive-variance retention ratio `A(r G, β) / A(G, β)` equals `r`, independent of the
selection gradient `β` (whenever `A(G, β) > 0`). -/
theorem adaptiveVariance_scalar_drift_ratio {G : I → I → ℝ} {β : I → ℝ}
    (hpos : 0 < adaptiveVariance G β) (r : ℝ) :
    adaptiveVariance (fun i j => r * G i j) β / adaptiveVariance G β = r := by
  rw [adaptiveVariance_scalar_drift]
  exact mul_div_cancel_right₀ r (ne_of_gt hpos)

end AdaptiveVariance

end CategoricalEcologyProofs
