import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CategoricalEcologyProofs.Finite.BipartiteNetworks

Formal verification of bipartite ecological interaction network invariants
(`BipartiteEcologicalNetworks.jl`, `CategoricalEcology.OpenBipartiteCospan`) over any
ordered field `K` (including `ℚ` and `ℝ`):

* `row_sum_barber_zero`, `col_sum_barber_zero`, `total_sum_barber_zero`: Barber's (2007)
  bipartite modularity matrix `B_{ij} = A_{ij} - k_i d_j / m` has identically zero row sums,
  column sums, and total sum whenever total weight `m = ∑_{i,j} A_{ij} ≠ 0`.
* `barberModularity_trivial_zero`: assigning every row and column species to a single shared
  module yields exact `Q_B = 0`.
* `barberModularity_bounds` and `barberModularity_abs_le_one`: for any nonnegative
  interaction matrix `A` with `m > 0` and any partition `(c_R, c_C)`, `-1 ≤ Q_B ≤ 1`.
* `feasibleCone_pos_cone` and `feasibleCone_convex`: the mutualistic linear feasibility cone
  `{r | ∃ x > 0, M x = r}` is closed under positive conic combinations and convex
  combinations.
* `nodfPair_eq_zero_of_le`, `nodfPair_mem_Icc`, `nodfPair_eq_one_of_subset`: binary NODF
  pairwise nestedness scores vanish whenever `k_i ≤ k_j`, always lie in `[0, 1]`, and equal
  `1` under strict nestedness (`N(j) ⊆ N(i)` with `k_j < k_i`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalEcologyProofs

open Finset

section BarberModularity

variable {R C M K : Type} [Fintype R] [Fintype C]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Row marginal degree / strength `k_i = ∑_j A_{ij}`. -/
def rowStrength (A : R → C → K) (i : R) : K :=
  ∑ j : C, A i j

/-- Column marginal degree / strength `d_j = ∑_i A_{ij}`. -/
def colStrength (A : R → C → K) (j : C) : K :=
  ∑ i : R, A i j

/-- Total interaction weight `m = ∑_i ∑_j A_{ij}`. -/
def totalWeight (A : R → C → K) : K :=
  ∑ i : R, ∑ j : C, A i j

/-- Barber's (2007) bipartite modularity matrix `B_{ij} = A_{ij} - k_i d_j / m`. -/
def barberMatrix (A : R → C → K) (i : R) (j : C) : K :=
  A i j - rowStrength A i * colStrength A j / totalWeight A

/-- Barber's (2007) / Beckett's (2016) bipartite modularity `Q_B` for row/column module
assignments `(cR, cC)`. -/
def barberModularity [DecidableEq M] (A : R → C → K) (cR : R → M) (cC : C → M) : K :=
  (∑ i : R, ∑ j : C, if cR i = cC j then barberMatrix A i j else 0) / totalWeight A

private lemma sum_rowStrength (A : R → C → K) :
    ∑ i : R, rowStrength A i = totalWeight A := rfl

private lemma sum_colStrength (A : R → C → K) :
    ∑ j : C, colStrength A j = totalWeight A := by
  unfold colStrength totalWeight
  exact Finset.sum_comm

/-- Exact null-model balance along every row: `∑_j B_{ij} = 0`. -/
theorem row_sum_barber_zero {A : R → C → K} (hm : totalWeight A ≠ 0) (i : R) :
    ∑ j : C, barberMatrix A i j = 0 := by
  unfold barberMatrix
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, sum_colStrength]
  change rowStrength A i - rowStrength A i * totalWeight A / totalWeight A = 0
  rw [mul_div_cancel_right₀ _ hm, sub_self]

/-- Exact null-model balance along every column: `∑_i B_{ij} = 0`. -/
theorem col_sum_barber_zero {A : R → C → K} (hm : totalWeight A ≠ 0) (j : C) :
    ∑ i : R, barberMatrix A i j = 0 := by
  unfold barberMatrix
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sum_rowStrength]
  change colStrength A j - totalWeight A * colStrength A j / totalWeight A = 0
  rw [mul_div_cancel_left₀ _ hm, sub_self]

/-- Exact total null-model balance: `∑_i ∑_j B_{ij} = 0`. -/
theorem total_sum_barber_zero {A : R → C → K} (hm : totalWeight A ≠ 0) :
    ∑ i : R, ∑ j : C, barberMatrix A i j = 0 := by
  simp_rw [row_sum_barber_zero hm, Finset.sum_const_zero]

/-- Assigning every row species and column species to a single shared module `g` produces
exact Barber modularity `Q_B = 0`. -/
theorem barberModularity_trivial_zero [DecidableEq M] {A : R → C → K}
    (hm : totalWeight A ≠ 0) (g : M) :
    barberModularity A (fun _ => g) (fun _ => g) = 0 := by
  unfold barberModularity
  simp only [↓reduceIte, total_sum_barber_zero hm, zero_div]

/-- Exact Barber modularity bounds `-1 ≤ Q_B ≤ 1` for any nonnegative bipartite interaction
matrix `A` with positive total weight `m > 0` and any module partition `(cR, cC)`. -/
theorem barberModularity_bounds [DecidableEq M] {A : R → C → K}
    (hA : ∀ i j, 0 ≤ A i j) (hm : 0 < totalWeight A) (cR : R → M) (cC : C → M) :
    -1 ≤ barberModularity A cR cC ∧ barberModularity A cR cC ≤ 1 := by
  have hk_nn : ∀ i : R, 0 ≤ rowStrength A i := fun i => Finset.sum_nonneg fun j _ => hA i j
  have hd_nn : ∀ j : C, 0 ≤ colStrength A j := fun j => Finset.sum_nonneg fun i _ => hA i j
  have hnull_nn : ∀ i : R, ∀ j : C, 0 ≤ rowStrength A i * colStrength A j / totalWeight A :=
    fun i j => div_nonneg (mul_nonneg (hk_nn i) (hd_nn j)) (le_of_lt hm)
  have hnum_upper :
      (∑ i : R, ∑ j : C, if cR i = cC j then barberMatrix A i j else 0) ≤ totalWeight A := by
    unfold totalWeight
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · unfold barberMatrix
      linarith [hnull_nn i j]
    · exact hA i j
  have hnum_lower :
      -totalWeight A ≤ ∑ i : R, ∑ j : C, if cR i = cC j then barberMatrix A i j else 0 := by
    have hnull_sum :
        ∑ i : R, ∑ j : C, rowStrength A i * colStrength A j / totalWeight A = totalWeight A := by
      calc
        ∑ i : R, ∑ j : C, rowStrength A i * colStrength A j / totalWeight A
            = ∑ i : R, (rowStrength A i * ∑ j : C, colStrength A j) / totalWeight A := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = ∑ i : R, rowStrength A i * totalWeight A / totalWeight A := by
              simp_rw [sum_colStrength]
        _ = ∑ i : R, rowStrength A i := by
              refine Finset.sum_congr rfl fun i _ => mul_div_cancel_right₀ _ (ne_of_gt hm)
        _ = totalWeight A := sum_rowStrength A
    rw [← hnull_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · unfold barberMatrix
      linarith [hA i j]
    · linarith [hnull_nn i j]
  unfold barberModularity
  constructor
  · rw [le_div_iff₀ hm]
    linarith
  · rw [div_le_iff₀ hm]
    linarith

/-- Absolute-value formulation `|Q_B| ≤ 1` of Barber modularity bounds. -/
theorem barberModularity_abs_le_one [DecidableEq M] {A : R → C → K}
    (hA : ∀ i j, 0 ≤ A i j) (hm : 0 < totalWeight A) (cR : R → M) (cC : C → M) :
    |barberModularity A cR cC| ≤ 1 :=
  abs_le.mpr (barberModularity_bounds hA hm cR cC)

end BarberModularity

section MutualisticFeasibilityCone

variable {S K : Type} [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Linear feasibility predicate for a mutualistic / Lotka–Volterra interaction matrix `M`:
intrinsic growth vector `r` lies in the feasibility cone iff there exists a strictly positive
equilibrium `x > 0` satisfying `M x = r`. -/
def IsFeasibleEq (M : S → S → K) (r : S → K) : Prop :=
  ∃ x : S → K, (∀ i : S, 0 < x i) ∧ ∀ i : S, ∑ j : S, M i j * x j = r i

/-- **Positive Conic Closure of the Feasibility Domain**: any positive linear combination
`a r₁ + b r₂` (`a, b > 0`) of feasible growth-rate vectors admits the strictly positive
equilibrium `a x₁ + b x₂`. -/
theorem feasibleCone_pos_cone {M : S → S → K} {r₁ r₂ : S → K} {a b : K}
    (h₁ : IsFeasibleEq M r₁) (h₂ : IsFeasibleEq M r₂) (ha : 0 < a) (hb : 0 < b) :
    IsFeasibleEq M (fun i => a * r₁ i + b * r₂ i) := by
  rcases h₁ with ⟨x₁, hx₁, heq₁⟩
  rcases h₂ with ⟨x₂, hx₂, heq₂⟩
  refine ⟨fun j => a * x₁ j + b * x₂ j, ?_, ?_⟩
  · intro j
    exact add_pos (mul_pos ha (hx₁ j)) (mul_pos hb (hx₂ j))
  · intro i
    calc
      ∑ j : S, M i j * (a * x₁ j + b * x₂ j)
          = ∑ j : S, (a * (M i j * x₁ j) + b * (M i j * x₂ j)) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : S, a * (M i j * x₁ j)) + (∑ j : S, b * (M i j * x₂ j)) :=
            Finset.sum_add_distrib
      _ = a * (∑ j : S, M i j * x₁ j) + b * (∑ j : S, M i j * x₂ j) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = a * r₁ i + b * r₂ i := by rw [heq₁ i, heq₂ i]

/-- **Convexity of the Mutualistic Feasibility Domain**: any convex combination
`t r₁ + (1 - t) r₂` (`0 ≤ t ≤ 1`) of feasible growth-rate vectors remains feasible. -/
theorem feasibleCone_convex {M : S → S → K} {r₁ r₂ : S → K} {t : K}
    (h₁ : IsFeasibleEq M r₁) (h₂ : IsFeasibleEq M r₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsFeasibleEq M (fun i => t * r₁ i + (1 - t) * r₂ i) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using h₂
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · simpa using h₁
    · exact feasibleCone_pos_cone h₁ h₂ ht_pos (sub_pos.mpr ht_lt)

end MutualisticFeasibilityCone

section BinaryNODF

variable {R C K : Type} [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Binary row degree `k_i = |{c ∈ C : A i c = true}|`. -/
def rowDegree (A : R → C → Bool) (i : R) : ℕ :=
  (Finset.univ.filter fun c : C => A i c = true).card

/-- Number of shared column partners between rows `i` and `j`. -/
def sharedOverlap (A : R → C → Bool) (i j : R) : ℕ :=
  (Finset.univ.filter fun c : C => A i c = true ∧ A j c = true).card

/-- Normalised Almeida-Neto et al. (2008) pairwise binary NODF contribution in `[0, 1]`
(before percentage scaling by 100): equals `sharedOverlap / k_j` when `k_i > k_j > 0`, and
`0` whenever decreasing fill fails (`k_i ≤ k_j` or `k_j = 0`). -/
def nodfPair (A : R → C → Bool) (i j : R) : K :=
  if rowDegree A j < rowDegree A i ∧ 0 < rowDegree A j then
    (sharedOverlap A i j : K) / (rowDegree A j : K)
  else
    0

/-- Decreasing-fill rule: the pairwise NODF contribution vanishes whenever `k_i ≤ k_j`. -/
theorem nodfPair_eq_zero_of_le (A : R → C → Bool) {i j : R}
    (hle : rowDegree A i ≤ rowDegree A j) :
    nodfPair (K := K) A i j = 0 := by
  unfold nodfPair
  have hnot : ¬ (rowDegree A j < rowDegree A i ∧ 0 < rowDegree A j) := by
    intro h
    exact not_lt_of_ge hle h.1
  simp [hnot]

/-- Every pairwise NODF contribution lies in `[0, 1]`. -/
theorem nodfPair_mem_Icc (A : R → C → Bool) (i j : R) :
    0 ≤ nodfPair (K := K) A i j ∧ nodfPair (K := K) A i j ≤ 1 := by
  unfold nodfPair
  split_ifs with h
  · have hsub :
        (Finset.univ.filter fun c : C => A i c = true ∧ A j c = true) ⊆
          (Finset.univ.filter fun c : C => A j c = true) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.2
    have hcard : sharedOverlap A i j ≤ rowDegree A j := Finset.card_le_card hsub
    have hden_pos : (0 : K) < (rowDegree A j : K) := by exact_mod_cast h.2
    have hnum_nn : (0 : K) ≤ (sharedOverlap A i j : K) := Nat.cast_nonneg _
    have hcard_K : (sharedOverlap A i j : K) ≤ (rowDegree A j : K) := by exact_mod_cast hcard
    exact ⟨div_nonneg hnum_nn (le_of_lt hden_pos),
      (div_le_iff₀ hden_pos).mpr (by simpa [one_mul] using hcard_K)⟩
  · exact ⟨le_refl 0, zero_le_one⟩

/-- Perfect nestedness: when row `j` has strictly smaller positive degree than row `i` and
all of `j`'s partners are also partners of `i`, the pairwise NODF score attains `1`. -/
theorem nodfPair_eq_one_of_subset (A : R → C → Bool) {i j : R}
    (hdeg : rowDegree A j < rowDegree A i) (hpos : 0 < rowDegree A j)
    (hsub : ∀ c : C, A j c = true → A i c = true) :
    nodfPair (K := K) A i j = 1 := by
  unfold nodfPair
  rw [if_pos ⟨hdeg, hpos⟩]
  have heq : sharedOverlap A i j = rowDegree A j := by
    unfold sharedOverlap rowDegree
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun hj => ⟨hsub c hj, hj⟩⟩
  rw [heq]
  have hden_ne : (rowDegree A j : K) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  exact div_self hden_ne

end BinaryNODF

end CategoricalEcologyProofs
