import CategoricalEcologyProofs.Finite.EffectivePopulationSize
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CategoricalEcologyProofs.Finite.Wave7Categorical

Formal Lean 4.30 verification of the Wave 7 categorical structures in `CategoricalEcology.jl`:

1. **Evidence-grade bounded meet-semilattice** (`ModelProvenance.jl`):
   `meet_comm`, `meet_assoc`, `meet_idem`, `meet_le_left`, `meet_le_right`,
   `knowledge_gap_absorbing`, `meetGradeList_le_mem`, `meetGradeList_append`, and
   `meetGradeList_knowledgeGap_of_mem`.
2. **Inverse-variance meta-pooling convexity & contraction** (`EcologicalMetaAnalysis.jl`):
   `ivw_weights_sum_one`, `ivw_pooled_between_bounds`, `ivw_pooled_between_min_max`,
   `ivw_variance_le_each`, and `ivw_barycentre_contracts`.
3. **Exact Shapley variance-allocation conservation** (`EcologicalSensitivity.jl`):
   `shapley_sum_eq_one_of_normalized`, `exactPermShapley_sum_eq_grand`, and
   `exactPermShapley_normalized_sum_one`.
4. **Multi-generation Ryman–Laikre retention sub-multiplicativity** (`AssistedAdaptationDesign.jl`):
   `rymanLaikreNe_pos`, `rymanLaikreNe_le_sum`, `cumRetentionRat_append`,
   `cumRetentionRat_submultiplicative`, and `rymanLaikre_cumRetention_submultiplicative`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalEcologyProofs

open Finset

/-! ### 1. Evidence-Grade Meet-Semilattice (`ModelProvenance`) -/

section ProvenanceLattice

/-- Five-level provenance evidence grade ordered by empirical strength:
`knowledgeGap < expertElicitation < proxyTaxon < metaAnalysis < empirical`. -/
inductive EvidenceGrade where
  | knowledgeGap
  | expertElicitation
  | proxyTaxon
  | metaAnalysis
  | empirical
  deriving DecidableEq, Repr

/-- Ordinal rank of an `EvidenceGrade` (`0` = `:knowledge_gap`, ..., `4` = `:empirical`). -/
def EvidenceGrade.rank : EvidenceGrade → ℕ
  | .knowledgeGap => 0
  | .expertElicitation => 1
  | .proxyTaxon => 2
  | .metaAnalysis => 3
  | .empirical => 4

/-- Bounded meet-semilattice binary meet (`a ∧ b`) on evidence grades. -/
def meetGrade (a b : EvidenceGrade) : EvidenceGrade :=
  if a.rank ≤ b.rank then a else b

/-- Composite evidence grade across a list of constituent parameter grades, with top identity
`:empirical`. -/
def meetGradeList (gs : List EvidenceGrade) : EvidenceGrade :=
  gs.foldr meetGrade .empirical

theorem meetGrade_rank (a b : EvidenceGrade) :
    (meetGrade a b).rank = min a.rank b.rank := by
  cases a <;> cases b <;> rfl

/-- Commutativity of evidence-grade meet (`a ∧ b = b ∧ a`). -/
theorem meet_comm (a b : EvidenceGrade) : meetGrade a b = meetGrade b a := by
  cases a <;> cases b <;> rfl

/-- Associativity of evidence-grade meet (`(a ∧ b) ∧ c = a ∧ (b ∧ c)`). -/
theorem meet_assoc (a b c : EvidenceGrade) :
    meetGrade (meetGrade a b) c = meetGrade a (meetGrade b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Idempotence of evidence-grade meet (`a ∧ a = a`). -/
theorem meet_idem (a : EvidenceGrade) : meetGrade a a = a := by
  cases a <;> rfl

/-- Left downward monotonicity (`rank (a ∧ b) ≤ rank a`). -/
theorem meet_le_left (a b : EvidenceGrade) : (meetGrade a b).rank ≤ a.rank := by
  cases a <;> cases b <;> decide

/-- Right downward monotonicity (`rank (a ∧ b) ≤ rank b`). -/
theorem meet_le_right (a b : EvidenceGrade) : (meetGrade a b).rank ≤ b.rank := by
  cases a <;> cases b <;> decide

/-- `:empirical` is the top identity element on the left. -/
theorem meet_empirical_left (a : EvidenceGrade) : meetGrade .empirical a = a := by
  cases a <;> rfl

/-- `:empirical` is the top identity element on the right. -/
theorem meet_empirical_right (a : EvidenceGrade) : meetGrade a .empirical = a := by
  cases a <;> rfl

/-- `:knowledge_gap` is absorbing on both sides: composing any component with a
`:knowledge_gap` can never upgrade the composite grade above `:knowledge_gap`. -/
theorem knowledge_gap_absorbing (a : EvidenceGrade) :
    meetGrade a .knowledgeGap = .knowledgeGap ∧
    meetGrade .knowledgeGap a = .knowledgeGap := by
  cases a <;> exact ⟨rfl, rfl⟩

/-- Monotonicity across any list of grades: the composite grade never exceeds any member. -/
theorem meetGradeList_le_mem {gs : List EvidenceGrade} {g : EvidenceGrade} (h : g ∈ gs) :
    (meetGradeList gs).rank ≤ g.rank := by
  induction gs with
  | nil => cases h
  | cons x xs ih =>
    simp only [meetGradeList, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact meet_le_left g (meetGradeList xs)
    · exact le_trans (meet_le_right x (meetGradeList xs)) (ih hxs)

/-- Monoidal homomorphism: concatenating two parameter grade lists meets their composites. -/
theorem meetGradeList_append (xs ys : List EvidenceGrade) :
    meetGradeList (xs ++ ys) = meetGrade (meetGradeList xs) (meetGradeList ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, meetGradeList, List.foldr_nil]
    exact (meet_empirical_left (meetGradeList ys)).symm
  | cons x xs ih =>
    simp only [List.cons_append, meetGradeList, List.foldr_cons]
    rw [show List.foldr meetGrade .empirical (xs ++ ys) = meetGradeList (xs ++ ys) from rfl]
    rw [ih, meet_assoc]
    rfl

/-- List-level `:knowledge_gap` absorption: if any constituent parameter is a
`:knowledge_gap`, the composite grade is `:knowledge_gap`. -/
theorem meetGradeList_knowledgeGap_of_mem {gs : List EvidenceGrade}
    (h : .knowledgeGap ∈ gs) :
    meetGradeList gs = .knowledgeGap := by
  induction gs with
  | nil => cases h
  | cons x xs ih =>
    simp only [meetGradeList, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact (knowledge_gap_absorbing (meetGradeList xs)).2
    · rw [show List.foldr meetGrade .empirical xs = meetGradeList xs from rfl, ih hxs]
      exact (knowledge_gap_absorbing x).1

end ProvenanceLattice

/-! ### 2. Inverse-Variance Pooling Convexity & Contraction (`EcologicalMetaAnalysis`) -/

section InverseVariancePooling

/-- Total inverse-variance precision `∑_i 1 / v_i`. -/
def ivwTotalPrec {n : ℕ} (v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, (v i)⁻¹

/-- Normalised inverse-variance weight `w_i = (1 / v_i) / ∑_j (1 / v_j)`. -/
def ivwWeight {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : ℚ :=
  (v i)⁻¹ / ivwTotalPrec v

/-- Inverse-variance pooled effect estimate `μ̂ = ∑_i w_i y_i`. -/
def ivwPooledMean {n : ℕ} (y v : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ivwWeight v i * y i

/-- Inverse-variance pooled variance `V_pool = 1 / ∑_i (1 / v_i)`. -/
def ivwPooledVar {n : ℕ} (v : Fin n → ℚ) : ℚ :=
  (ivwTotalPrec v)⁻¹

/-- Total inverse-variance precision is strictly positive whenever `n > 0` and all `v_i > 0`. -/
theorem ivwTotalPrec_pos {n : ℕ} {v : Fin n → ℚ} (hn : 0 < n) (hv : ∀ i, 0 < v i) :
    0 < ivwTotalPrec v := by
  unfold ivwTotalPrec
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (hv i)) hne

/-- Every inverse-variance weight is strictly positive whenever `n > 0` and all `v_i > 0`. -/
theorem ivwWeight_pos {n : ℕ} {v : Fin n → ℚ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (i : Fin n) :
    0 < ivwWeight v i := by
  exact div_pos (inv_pos.mpr (hv i)) (ivwTotalPrec_pos hn hv)

/-- Normalised inverse-variance weights sum identically to `1`. -/
theorem ivw_weights_sum_one {n : ℕ} {v : Fin n → ℚ} (hn : 0 < n) (hv : ∀ i, 0 < v i) :
    ∑ i : Fin n, ivwWeight v i = 1 := by
  unfold ivwWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (ivwTotalPrec_pos hn hv))

/-- Convexity bound: if every study effect lies in `[lo, hi]`, so does the IVW pooled mean. -/
theorem ivw_pooled_between_bounds {n : ℕ} {y v : Fin n → ℚ} (hn : 0 < n) (hv : ∀ i, 0 < v i)
    {lo hi : ℚ} (hlo : ∀ i, lo ≤ y i) (hhi : ∀ i, y i ≤ hi) :
    lo ≤ ivwPooledMean y v ∧ ivwPooledMean y v ≤ hi := by
  have hw_nn : ∀ i : Fin n, 0 ≤ ivwWeight v i := fun i => le_of_lt (ivwWeight_pos hn hv i)
  have hw1 : ∑ i : Fin n, ivwWeight v i = 1 := ivw_weights_sum_one hn hv
  constructor
  · calc
      lo = (∑ i : Fin n, ivwWeight v i) * lo := by rw [hw1, one_mul]
      _ = ∑ i : Fin n, ivwWeight v i * lo := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin n, ivwWeight v i * y i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlo i) (hw_nn i)
  · calc
      ∑ i : Fin n, ivwWeight v i * y i ≤ ∑ i : Fin n, ivwWeight v i * hi :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hhi i) (hw_nn i)
      _ = (∑ i : Fin n, ivwWeight v i) * hi := (Finset.sum_mul _ _ _).symm
      _ = hi := by rw [hw1, one_mul]

/-- Exact convex-hull theorem: the IVW pooled mean lies between `min_i y_i` and `max_i y_i`. -/
theorem ivw_pooled_between_min_max {n : ℕ} {y v : Fin n → ℚ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) (hv : ∀ i, 0 < v i) :
    Finset.univ.inf' hne y ≤ ivwPooledMean y v ∧
    ivwPooledMean y v ≤ Finset.univ.sup' hne y := by
  rcases hne with ⟨i0, _⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i0.val) i0.isLt
  exact ivw_pooled_between_bounds hn hv
    (fun i => Finset.inf'_le y (Finset.mem_univ i))
    (fun i => Finset.le_sup' y (Finset.mem_univ i))

/-- Pooled inverse-variance is strictly positive whenever `n > 0` and all `v_i > 0`. -/
theorem ivw_variance_pos {n : ℕ} {v : Fin n → ℚ} (hn : 0 < n) (hv : ∀ i, 0 < v i) :
    0 < ivwPooledVar v :=
  inv_pos.mpr (ivwTotalPrec_pos hn hv)

/-- Variance contraction: the IVW pooled variance never exceeds any individual study's
effective variance `v_i`. -/
theorem ivw_variance_le_each {n : ℕ} {v : Fin n → ℚ} (hv : ∀ i, 0 < v i)
    (i : Fin n) :
    ivwPooledVar v ≤ v i := by
  have hterm : (v i)⁻¹ ≤ ivwTotalPrec v := by
    unfold ivwTotalPrec
    exact Finset.single_le_sum (fun j _ => le_of_lt (inv_pos.mpr (hv j))) (Finset.mem_univ i)
  have hinv := inv_anti₀ (inv_pos.mpr (hv i)) hterm
  rwa [inv_inv] at hinv

/-- Lawvere metric barycentre contraction: every study's distance to the IVW pooled mean is
bounded above by the study diameter `max_j y_j - min_j y_j`. -/
theorem ivw_barycentre_contracts {n : ℕ} {y v : Fin n → ℚ}
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) (hv : ∀ i, 0 < v i) (i : Fin n) :
    |y i - ivwPooledMean y v| ≤ Finset.univ.sup' hne y - Finset.univ.inf' hne y := by
  rcases ivw_pooled_between_min_max hne hv with ⟨hlo, hhi⟩
  have hy_lo : Finset.univ.inf' hne y ≤ y i := Finset.inf'_le y (Finset.mem_univ i)
  have hy_hi : y i ≤ Finset.univ.sup' hne y := Finset.le_sup' y (Finset.mem_univ i)
  rw [abs_le]
  constructor <;> linarith

end InverseVariancePooling

/-! ### 3. Shapley Efficiency Conservation (`EcologicalSensitivity`) -/

section ShapleyEfficiency

/-- Normalised Shapley variance share `Sh_i = φ_i / V`. -/
def shapleyNormalized {n : ℕ} (φ : Fin n → ℚ) (V : ℚ) (i : Fin n) : ℚ :=
  φ i / V

/-- Normalised Shapley effects sum identically to `1` whenever unnormalised attributions
conserve total variance `∑_i φ_i = V ≠ 0`. -/
theorem shapley_sum_eq_one_of_normalized {n : ℕ} {φ : Fin n → ℚ} {V : ℚ}
    (hV : V ≠ 0) (hsum : ∑ i : Fin n, φ i = V) :
    ∑ i : Fin n, shapleyNormalized φ V i = 1 := by
  unfold shapleyNormalized
  rw [← Finset.sum_div, hsum, div_self hV]

/-- Elements appearing strictly before position `k` in permutation `σ`. -/
def permPrefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => (σ.symm j).val < k

/-- Marginal contribution of variable `i` along permutation `σ` in a variance game `val`. -/
def permMarginal {n : ℕ} (val : Finset (Fin n) → ℚ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℚ :=
  val (insert i (permPrefix σ (σ.symm i).val)) - val (permPrefix σ (σ.symm i).val)

/-- Exact permutation-averaged Shapley variance attribution `φ_i(val)`. -/
def exactPermShapley {n : ℕ} (val : Finset (Fin n) → ℚ) (i : Fin n) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), permMarginal val σ i) / (Nat.factorial n : ℚ)

private lemma permPrefix_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permPrefix σ 0 = ∅ := by
  ext j
  simp [permPrefix]

private lemma permPrefix_full {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permPrefix σ n = Finset.univ := by
  ext j
  simp [permPrefix]

private lemma permPrefix_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    insert (σ k) (permPrefix σ k.val) = permPrefix σ (k.val + 1) := by
  ext j
  simp only [Finset.mem_insert, permPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hlt)
    · simp
    · exact Nat.lt_succ_of_lt hlt
  · intro hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr h
    · left
      have heq : σ.symm j = k := Fin.ext h
      exact (Equiv.symm_apply_eq σ).mp heq

private lemma fin_sum_telescope {n : ℕ} (f : ℕ → ℚ) :
    ∑ k : Fin n, (f (k.val + 1) - f k.val) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast :
        (∑ k : Fin m, (f (k.castSucc.val + 1) - f k.castSucc.val)) = f m - f 0 := by
      simpa using ih
    rw [hcast]
    simp only [Fin.val_last]
    ring

private lemma permMarginal_sum_eq {n : ℕ} (val : Finset (Fin n) → ℚ) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, permMarginal val σ i = val Finset.univ - val ∅ := by
  rw [← Equiv.sum_comp σ (fun i => permMarginal val σ i)]
  have hterm : ∀ k : Fin n,
      permMarginal val σ (σ k) =
        val (permPrefix σ (k.val + 1)) - val (permPrefix σ k.val) := by
    intro k
    unfold permMarginal
    simp only [Equiv.symm_apply_apply]
    rw [permPrefix_succ σ k]
  simp_rw [hterm]
  rw [fin_sum_telescope (fun m => val (permPrefix σ m)), permPrefix_full, permPrefix_zero]

/-- Exact permutation Shapley efficiency: for every finite variance game `val` with
`val ∅ = 0`, the sum of exact Shapley attributions equals the grand total variance
`val Finset.univ`. -/
theorem exactPermShapley_sum_eq_grand {n : ℕ} (val : Finset (Fin n) → ℚ) (h0 : val ∅ = 0) :
    ∑ i : Fin n, exactPermShapley val i = val Finset.univ := by
  unfold exactPermShapley
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [permMarginal_sum_eq val, h0, sub_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfact : (Nat.factorial n : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  exact mul_div_cancel_left₀ (val Finset.univ) hfact

/-- Normalised exact permutation Shapley effects sum identically to `1` whenever
`val ∅ = 0` and `val Finset.univ ≠ 0`. -/
theorem exactPermShapley_normalized_sum_one {n : ℕ} (val : Finset (Fin n) → ℚ)
    (h0 : val ∅ = 0) (hV : val Finset.univ ≠ 0) :
    ∑ i : Fin n, shapleyNormalized (exactPermShapley val) (val Finset.univ) i = 1 :=
  shapley_sum_eq_one_of_normalized hV (exactPermShapley_sum_eq_grand val h0)

end ShapleyEfficiency

/-! ### 4. Multi-Generation Ryman–Laikre Retention Sub-Multiplicativity (`AssistedAdaptationDesign`) -/

section RymanLaikreRetention

/-- Exact Ryman–Laikre (1991) combined effective population size for captive contribution
fraction `x`, captive broodstock effective size `ne_c`, and wild effective size `ne_w`:
`N_e = 1 / (x^2 / ne_c + (1 - x)^2 / ne_w)`. -/
def rymanLaikreNe (x ne_c ne_w : ℚ) : ℚ :=
  (x ^ 2 / ne_c + (1 - x) ^ 2 / ne_w)⁻¹

/-- Ryman–Laikre effective size is strictly positive whenever `ne_c > 0` and `ne_w > 0`. -/
theorem rymanLaikreNe_pos {x ne_c ne_w : ℚ} (hc : 0 < ne_c) (hw : 0 < ne_w) :
    0 < rymanLaikreNe x ne_c ne_w := by
  unfold rymanLaikreNe
  apply inv_pos.mpr
  have h1 : 0 ≤ x ^ 2 / ne_c := div_nonneg (sq_nonneg x) (le_of_lt hc)
  have h2 : 0 ≤ (1 - x) ^ 2 / ne_w := div_nonneg (sq_nonneg (1 - x)) (le_of_lt hw)
  by_cases hx : x = 0
  · subst hx
    have hpos : 0 < (1 - (0 : ℚ)) ^ 2 / ne_w := by
      simpa using div_pos zero_lt_one hw
    linarith
  · have hpos : 0 < x ^ 2 / ne_c := div_pos (sq_pos_of_ne_zero hx) hc
    linarith

/-- Exact Ryman–Laikre upper bound (achieved at optimal allocation `x = ne_c / (ne_c + ne_w)`):
`N_e(x, ne_c, ne_w) ≤ ne_c + ne_w`. -/
theorem rymanLaikreNe_le_sum {x ne_c ne_w : ℚ} (hc : 0 < ne_c) (hw : 0 < ne_w) :
    rymanLaikreNe x ne_c ne_w ≤ ne_c + ne_w := by
  unfold rymanLaikreNe
  have hsum_pos : 0 < ne_c + ne_w := add_pos hc hw
  have hden_pos : 0 < x ^ 2 / ne_c + (1 - x) ^ 2 / ne_w :=
    inv_pos.mp (rymanLaikreNe_pos hc hw)
  rw [inv_le_comm₀ hden_pos hsum_pos]
  rw [inv_le_iff_one_le_mul₀' hsum_pos]
  have hid : (ne_c + ne_w) * (x ^ 2 / ne_c + (1 - x) ^ 2 / ne_w) - 1 =
      (x * ne_w - (1 - x) * ne_c) ^ 2 / (ne_c * ne_w) := by
    field_simp [ne_of_gt hc, ne_of_gt hw]
    ring
  have hsq : 0 ≤ (x * ne_w - (1 - x) * ne_c) ^ 2 / (ne_c * ne_w) :=
    div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hc hw))
  linarith

/-- Monoidal homomorphism over `ℚ`: concatenating two bottleneck trajectories multiplies
their exact rational cumulative variance retentions. -/
theorem cumRetentionRat_append (ploidy : ℕ) (xs ys : List ℚ) :
    cumRetentionRat ploidy (xs ++ ys) =
      cumRetentionRat ploidy xs * cumRetentionRat ploidy ys := by
  simp [cumRetentionRat, List.map_append, List.prod_append]

/-- Sub-multiplicative monotonicity of multi-generation rational variance retention:
composing two valid bottleneck segments never increases retention above either segment. -/
theorem cumRetentionRat_submultiplicative {ploidy : ℕ} {xs ys : List ℚ}
    (hp : 1 ≤ ploidy)
    (hxs : ∀ n ∈ xs, (1 : ℚ) / (ploidy : ℚ) < n)
    (hys : ∀ n ∈ ys, (1 : ℚ) / (ploidy : ℚ) < n) :
    cumRetentionRat ploidy (xs ++ ys) ≤ cumRetentionRat ploidy xs ∧
    cumRetentionRat ploidy (xs ++ ys) ≤ cumRetentionRat ploidy ys := by
  have hqx_pos : 0 < cumRetentionRat ploidy xs := cumRetentionRat_pos hp hxs
  have hqx_le : cumRetentionRat ploidy xs ≤ 1 := cumRetentionRat_le_one hp hxs
  have hqy_pos : 0 < cumRetentionRat ploidy ys := cumRetentionRat_pos hp hys
  have hqy_le : cumRetentionRat ploidy ys ≤ 1 := cumRetentionRat_le_one hp hys
  rw [cumRetentionRat_append]
  constructor
  · calc
      cumRetentionRat ploidy xs * cumRetentionRat ploidy ys
          ≤ cumRetentionRat ploidy xs * 1 :=
        mul_le_mul_of_nonneg_left hqy_le (le_of_lt hqx_pos)
      _ = cumRetentionRat ploidy xs := mul_one _
  · calc
      cumRetentionRat ploidy xs * cumRetentionRat ploidy ys
          ≤ 1 * cumRetentionRat ploidy ys :=
        mul_le_mul_of_nonneg_right hqx_le (le_of_lt hqy_pos)
      _ = cumRetentionRat ploidy ys := one_mul _

/-- Map a multi-generation sequence of Ryman–Laikre parameters `(x_t, ne_c_t, ne_w_t)` to
its effective population size trajectory. -/
def rymanLaikreSeries (gens : List (ℚ × ℚ × ℚ)) : List ℚ :=
  gens.map fun g => rymanLaikreNe g.1 g.2.1 g.2.2

/-- Multi-generation Ryman–Laikre supportive-breeding retention composition is multiplicative
and sub-multiplicatively bounded above by the minimum of the constituent phases. -/
theorem rymanLaikre_cumRetention_submultiplicative {ploidy : ℕ}
    {g1 g2 : List (ℚ × ℚ × ℚ)}
    (hp : 1 ≤ ploidy)
    (h1 : ∀ n ∈ rymanLaikreSeries g1, (1 : ℚ) / (ploidy : ℚ) < n)
    (h2 : ∀ n ∈ rymanLaikreSeries g2, (1 : ℚ) / (ploidy : ℚ) < n) :
    cumRetentionRat ploidy (rymanLaikreSeries (g1 ++ g2)) =
      cumRetentionRat ploidy (rymanLaikreSeries g1) *
        cumRetentionRat ploidy (rymanLaikreSeries g2) ∧
    cumRetentionRat ploidy (rymanLaikreSeries (g1 ++ g2)) ≤
      min (cumRetentionRat ploidy (rymanLaikreSeries g1))
          (cumRetentionRat ploidy (rymanLaikreSeries g2)) := by
  have happ : rymanLaikreSeries (g1 ++ g2) = rymanLaikreSeries g1 ++ rymanLaikreSeries g2 := by
    simp [rymanLaikreSeries, List.map_append]
  rw [happ]
  rcases cumRetentionRat_submultiplicative hp h1 h2 with ⟨hle1, hle2⟩
  exact ⟨cumRetentionRat_append ploidy _ _, le_min hle1 hle2⟩

end RymanLaikreRetention

end CategoricalEcologyProofs
