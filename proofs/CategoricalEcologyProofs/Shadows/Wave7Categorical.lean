import CategoricalEcologyProofs.Certificate.Wave5Checkers

/-!
# SA-Pass shadow module: Wave 7 Categorical Theorems & `"provenance-pooling-bound/1"` Certificate

Claim `ce.wave7-categorical`, from `CategoricalEcologyProofs.Finite.Wave7Categorical` and
`RawProvenancePooling.accepts_sound`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.Wave7Categorical

open Finset CategoricalEcologyProofs CategoricalEcologyProofs.Certificate

abbrev Candidate : Prop :=
  -- Shadow 1: Evidence-grade bounded meet-semilattice & :knowledge_gap absorption
  ((∀ a b : EvidenceGrade, meetGrade a b = meetGrade b a) ∧
   (∀ a b c : EvidenceGrade, meetGrade (meetGrade a b) c = meetGrade a (meetGrade b c)) ∧
   (∀ a : EvidenceGrade, meetGrade a a = a) ∧
   (∀ a b : EvidenceGrade, (meetGrade a b).rank ≤ a.rank ∧ (meetGrade a b).rank ≤ b.rank) ∧
   (∀ a : EvidenceGrade,
      meetGrade a .knowledgeGap = .knowledgeGap ∧ meetGrade .knowledgeGap a = .knowledgeGap) ∧
   (∀ (gs : List EvidenceGrade) (g : EvidenceGrade), g ∈ gs → (meetGradeList gs).rank ≤ g.rank) ∧
   (∀ gs : List EvidenceGrade, .knowledgeGap ∈ gs → meetGradeList gs = .knowledgeGap)) ∧
  -- Shadow 2: Inverse-variance pooling convexity & contraction
  ((∀ {n : ℕ} {v : Fin n → ℚ}, 0 < n → (∀ i, 0 < v i) → ∑ i : Fin n, ivwWeight v i = 1) ∧
   (∀ {n : ℕ} {y v : Fin n → ℚ} (hne : (Finset.univ : Finset (Fin n)).Nonempty),
      (∀ i, 0 < v i) →
      Finset.univ.inf' hne y ≤ ivwPooledMean y v ∧
      ivwPooledMean y v ≤ Finset.univ.sup' hne y) ∧
   (∀ {n : ℕ} {v : Fin n → ℚ}, 0 < n → (∀ i, 0 < v i) →
      0 < ivwPooledVar v ∧ ∀ i : Fin n, ivwPooledVar v ≤ v i)) ∧
  -- Shadow 3: Shapley efficiency conservation & Ryman-Laikre retention sub-multiplicativity
  ((∀ {n : ℕ} {φ : Fin n → ℚ} {V : ℚ}, V ≠ 0 → ∑ i : Fin n, φ i = V →
      ∑ i : Fin n, shapleyNormalized φ V i = 1) ∧
   (∀ {n : ℕ} (val : Finset (Fin n) → ℚ), val ∅ = 0 → val Finset.univ ≠ 0 →
      ∑ i : Fin n, shapleyNormalized (exactPermShapley val) (val Finset.univ) i = 1) ∧
   (∀ {x ne_c ne_w : ℚ}, 0 < ne_c → 0 < ne_w →
      0 < rymanLaikreNe x ne_c ne_w ∧ rymanLaikreNe x ne_c ne_w ≤ ne_c + ne_w) ∧
   (∀ {ploidy : ℕ} {g1 g2 : List (ℚ × ℚ × ℚ)}, 1 ≤ ploidy →
      (∀ n ∈ rymanLaikreSeries g1, (1 : ℚ) / (ploidy : ℚ) < n) →
      (∀ n ∈ rymanLaikreSeries g2, (1 : ℚ) / (ploidy : ℚ) < n) →
      cumRetentionRat ploidy (rymanLaikreSeries (g1 ++ g2)) =
        cumRetentionRat ploidy (rymanLaikreSeries g1) *
          cumRetentionRat ploidy (rymanLaikreSeries g2) ∧
      cumRetentionRat ploidy (rymanLaikreSeries (g1 ++ g2)) ≤
        min (cumRetentionRat ploidy (rymanLaikreSeries g1))
            (cumRetentionRat ploidy (rymanLaikreSeries g2)))) ∧
  -- Shadow 4: Soundness of `"provenance-pooling-bound/1"` certificate checker
  (∀ r : RawProvenancePooling, checkProvenancePooling r = true →
    (∀ g ∈ r.grades, r.compositeGrade.rank ≤ g.rank) ∧
    (.knowledgeGap ∈ r.grades → r.compositeGrade = .knowledgeGap) ∧
    (∀ i : Fin r.k, 0 < r.w i) ∧
    (∑ i : Fin r.k, r.w i = 1) ∧
    (∀ hne : (Finset.univ : Finset (Fin r.k)).Nonempty,
      Finset.univ.inf' hne r.y ≤ r.pooledMean ∧ r.pooledMean ≤ Finset.univ.sup' hne r.y) ∧
    (0 < r.pooledVariance ∧ ∀ i : Fin r.k, r.pooledVariance ≤ r.v i))

/-- Evidence-grade meet-semilattice axioms (commutativity, associativity, idempotence,
downward monotonicity, and `:knowledge_gap` absorption). -/
abbrev Shadow1 : Prop :=
  (∀ a b : EvidenceGrade, meetGrade a b = meetGrade b a) ∧
  (∀ a b c : EvidenceGrade, meetGrade (meetGrade a b) c = meetGrade a (meetGrade b c)) ∧
  (∀ a : EvidenceGrade, meetGrade a a = a) ∧
  (∀ a b : EvidenceGrade, (meetGrade a b).rank ≤ a.rank ∧ (meetGrade a b).rank ≤ b.rank) ∧
  (∀ a : EvidenceGrade,
     meetGrade a .knowledgeGap = .knowledgeGap ∧ meetGrade .knowledgeGap a = .knowledgeGap) ∧
  (∀ (gs : List EvidenceGrade) (g : EvidenceGrade), g ∈ gs → (meetGradeList gs).rank ≤ g.rank) ∧
  (∀ gs : List EvidenceGrade, .knowledgeGap ∈ gs → meetGradeList gs = .knowledgeGap)

/-- Inverse-variance pooling convexity & contraction: weights sum to `1`, pooled mean lies
in `[min_i y_i, max_i y_i]`, and pooled variance lies in `(0, v_i]` for every study `i`. -/
abbrev Shadow2 : Prop :=
  (∀ {n : ℕ} {v : Fin n → ℚ}, 0 < n → (∀ i, 0 < v i) → ∑ i : Fin n, ivwWeight v i = 1) ∧
  (∀ {n : ℕ} {y v : Fin n → ℚ} (hne : (Finset.univ : Finset (Fin n)).Nonempty),
     (∀ i, 0 < v i) →
     Finset.univ.inf' hne y ≤ ivwPooledMean y v ∧
     ivwPooledMean y v ≤ Finset.univ.sup' hne y) ∧
  (∀ {n : ℕ} {v : Fin n → ℚ}, 0 < n → (∀ i, 0 < v i) →
     0 < ivwPooledVar v ∧ ∀ i : Fin n, ivwPooledVar v ≤ v i)

/-- Normalised and permutation-exact Shapley variance allocations sum to `1`, Ryman–Laikre
effective size lies in `(0, ne_c + ne_w]`, and multi-generation retention is multiplicative
and sub-multiplicative. -/
abbrev Shadow3 : Prop :=
  (∀ {n : ℕ} {φ : Fin n → ℚ} {V : ℚ}, V ≠ 0 → ∑ i : Fin n, φ i = V →
     ∑ i : Fin n, shapleyNormalized φ V i = 1) ∧
  (∀ {n : ℕ} (val : Finset (Fin n) → ℚ), val ∅ = 0 → val Finset.univ ≠ 0 →
     ∑ i : Fin n, shapleyNormalized (exactPermShapley val) (val Finset.univ) i = 1) ∧
  (∀ {x ne_c ne_w : ℚ}, 0 < ne_c → 0 < ne_w →
     0 < rymanLaikreNe x ne_c ne_w ∧ rymanLaikreNe x ne_c ne_w ≤ ne_c + ne_w) ∧
  (∀ {ploidy : ℕ} {g1 g2 : List (ℚ × ℚ × ℚ)}, 1 ≤ ploidy →
     (∀ n ∈ rymanLaikreSeries g1, (1 : ℚ) / (ploidy : ℚ) < n) →
     (∀ n ∈ rymanLaikreSeries g2, (1 : ℚ) / (ploidy : ℚ) < n) →
     cumRetentionRat ploidy (rymanLaikreSeries (g1 ++ g2)) =
       cumRetentionRat ploidy (rymanLaikreSeries g1) *
         cumRetentionRat ploidy (rymanLaikreSeries g2) ∧
     cumRetentionRat ploidy (rymanLaikreSeries (g1 ++ g2)) ≤
       min (cumRetentionRat ploidy (rymanLaikreSeries g1))
           (cumRetentionRat ploidy (rymanLaikreSeries g2)))

/-- Accepted `"provenance-pooling-bound/1"` certificates certify both evidence-grade meet
monotonicity / `:knowledge_gap` absorption and exact rational IVW pooling bounds. -/
abbrev Shadow4 : Prop :=
  ∀ r : RawProvenancePooling, checkProvenancePooling r = true →
    (∀ g ∈ r.grades, r.compositeGrade.rank ≤ g.rank) ∧
    (.knowledgeGap ∈ r.grades → r.compositeGrade = .knowledgeGap) ∧
    (∀ i : Fin r.k, 0 < r.w i) ∧
    (∑ i : Fin r.k, r.w i = 1) ∧
    (∀ hne : (Finset.univ : Finset (Fin r.k)).Nonempty,
      Finset.univ.inf' hne r.y ≤ r.pooledMean ∧ r.pooledMean ≤ Finset.univ.sup' hne r.y) ∧
    (0 < r.pooledVariance ∧ ∀ i : Fin r.k, r.pooledVariance ≤ r.v i)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-Pass anchor: `Wave7Categorical.lean` and `Wave5Checkers.lean` prove `Candidate`. -/
theorem anchor : Candidate :=
  ⟨⟨meet_comm,
    meet_assoc,
    meet_idem,
    fun a b => ⟨meet_le_left a b, meet_le_right a b⟩,
    knowledge_gap_absorbing,
    fun _ _ h => meetGradeList_le_mem h,
    fun _ h => meetGradeList_knowledgeGap_of_mem h⟩,
   ⟨fun hn hv => ivw_weights_sum_one hn hv,
    fun hne hv => ivw_pooled_between_min_max hne hv,
    fun hn hv => ⟨ivw_variance_pos hn hv, fun i => ivw_variance_le_each hv i⟩⟩,
   ⟨fun hV hsum => shapley_sum_eq_one_of_normalized hV hsum,
    fun val h0 hV => exactPermShapley_normalized_sum_one val h0 hV,
    fun hc hw => ⟨rymanLaikreNe_pos hc hw, rymanLaikreNe_le_sum hc hw⟩,
    fun hp h1 h2 => rymanLaikre_cumRetention_submultiplicative hp h1 h2⟩,
   fun r h => RawProvenancePooling.accepts_sound r h⟩

end CategoricalEcologyProofs.Shadows.Wave7Categorical
