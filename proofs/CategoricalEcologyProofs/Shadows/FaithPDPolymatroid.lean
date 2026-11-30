import CategoricalEcologyProofs.Finite.FaithPD

/-!
# SA-Pass shadow module: Faith's Phylogenetic Diversity is a polymatroid rank function

Claim `ce.faith-pd`, from `faithPD_empty`, `faithPD_nonneg`, `faithPD_monotone`,
`faithPD_submodular`, `faithPD_diminishing_returns`, and `faithPD_subadditive`.
The shadows unfold `faithPD` directly to the explicit branch-length sum over
`S.biUnion anc` and separate normalisation, monotonicity, submodularity, and
diminishing marginal phylogenetic returns.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.FaithPDPolymatroid

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  ∀ {X E K : Type} [DecidableEq X] [DecidableEq E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : E → K) (anc : X → Finset E),
    faithPD w anc ∅ = 0 ∧
    ((∀ e, 0 ≤ w e) →
      (∀ S, 0 ≤ faithPD w anc S) ∧
      (∀ A B, A ⊆ B → faithPD w anc A ≤ faithPD w anc B) ∧
      (∀ A B, faithPD w anc (A ∪ B) + faithPD w anc (A ∩ B) ≤ faithPD w anc A + faithPD w anc B) ∧
      (∀ A B x, A ⊆ B →
        faithPD w anc (insert x B) - faithPD w anc B ≤
          faithPD w anc (insert x A) - faithPD w anc A))

/-- Normalisation and nonnegativity of the branch-length sum over subtended ancestor edges. -/
abbrev Shadow1 : Prop :=
  ∀ {X E K : Type} [DecidableEq X] [DecidableEq E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : E → K) (anc : X → Finset E),
    (∑ e ∈ (∅ : Finset X).biUnion anc, w e) = 0 ∧
    ((∀ e, 0 ≤ w e) → ∀ S : Finset X, 0 ≤ ∑ e ∈ S.biUnion anc, w e)

/-- Monotonicity: adding taxa never reduces total subtended branch length. -/
abbrev Shadow2 : Prop :=
  ∀ {X E K : Type} [DecidableEq X] [DecidableEq E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : E → K) (anc : X → Finset E),
    (∀ e, 0 ≤ w e) → ∀ A B : Finset X, A ⊆ B →
      (∑ e ∈ A.biUnion anc, w e) ≤ ∑ e ∈ B.biUnion anc, w e

/-- Polymatroid submodularity on explicit ancestor-edge sums. -/
abbrev Shadow3 : Prop :=
  ∀ {X E K : Type} [DecidableEq X] [DecidableEq E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : E → K) (anc : X → Finset E),
    (∀ e, 0 ≤ w e) → ∀ A B : Finset X,
      (∑ e ∈ (A ∪ B).biUnion anc, w e) + (∑ e ∈ (A ∩ B).biUnion anc, w e) ≤
        (∑ e ∈ A.biUnion anc, w e) + (∑ e ∈ B.biUnion anc, w e)

/-- Diminishing marginal phylogenetic gain of conserving taxon `x` in a larger assemblage. -/
abbrev Shadow4 : Prop :=
  ∀ {X E K : Type} [DecidableEq X] [DecidableEq E]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : E → K) (anc : X → Finset E),
    (∀ e, 0 ≤ w e) → ∀ A B : Finset X, ∀ x : X, A ⊆ B →
      (∑ e ∈ (insert x B).biUnion anc, w e) - (∑ e ∈ B.biUnion anc, w e) ≤
        (∑ e ∈ (insert x A).biUnion anc, w e) - (∑ e ∈ A.biUnion anc, w e)

theorem forward1 : Candidate → Shadow1 := by
  intro hc X E K _ _ _ _ _ w anc
  exact ⟨(hc w anc).1, fun hw => ((hc w anc).2 hw).1⟩

theorem forward2 : Candidate → Shadow2 := by
  intro hc X E K _ _ _ _ _ w anc hw
  exact ((hc w anc).2 hw).2.1

theorem forward3 : Candidate → Shadow3 := by
  intro hc X E K _ _ _ _ _ w anc hw
  exact ((hc w anc).2 hw).2.2.1

theorem forward4 : Candidate → Shadow4 := by
  intro hc X E K _ _ _ _ _ w anc hw
  exact ((hc w anc).2 hw).2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro s1 s2 s3 s4 X E K _ _ _ _ _ w anc
  exact ⟨(s1 w anc).1, fun hw =>
    ⟨(s1 w anc).2 hw, s2 w anc hw, s3 w anc hw, s4 w anc hw⟩⟩

/-- SA-Pass anchor: the cited theorems in `FaithPD.lean` prove `Candidate` as stated. -/
theorem anchor : Candidate := by
  intro X E K _ _ _ _ _ w anc
  exact ⟨faithPD_empty w anc, fun hw =>
    ⟨faithPD_nonneg hw anc,
     fun _ _ h => faithPD_monotone hw anc h,
     fun A B => faithPD_submodular hw anc A B,
     fun _ _ x h => faithPD_diminishing_returns hw anc h x⟩⟩

end CategoricalEcologyProofs.Shadows.FaithPDPolymatroid
