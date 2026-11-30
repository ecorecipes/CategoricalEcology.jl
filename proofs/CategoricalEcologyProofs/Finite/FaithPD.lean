import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# CategoricalEcologyProofs.Finite.FaithPD

Formal verification of Faith's (1992) Phylogenetic Diversity (`BiodiversityMetrics.faith_pd`,
`CategoricalEcology.PolymatroidFunctor`) as a normalised, monotone, submodular, subadditive
polymatroid rank function over any ordered field `K` (including `ℚ` and `ℝ`).

## Results

* `faithPD_empty`: `PD(∅) = 0`.
* `faithPD_nonneg`: `0 ≤ PD(S)` for nonnegative branch lengths.
* `faithPD_monotone`: `A ⊆ B → PD(A) ≤ PD(B)`.
* `faithPD_submodular`: `PD(A ∪ B) + PD(A ∩ B) ≤ PD(A) + PD(B)`.
* `faithPD_diminishing_returns`: marginal phylogenetic gain of adding taxon `x` is
  non-increasing (`A ⊆ B → PD(insert x B) - PD(B) ≤ PD(insert x A) - PD(A)`).
* `faithPD_subadditive`: `PD(A ∪ B) ≤ PD(A) + PD(B)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalEcologyProofs

open Finset

section FaithPD

variable {X E K : Type} [DecidableEq X] [DecidableEq E]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Ancestor edges subtended by a taxon subset `S`. -/
def activeEdges (anc : X → Finset E) (S : Finset X) : Finset E :=
  S.biUnion anc

/-- Faith's Phylogenetic Diversity: total branch length of ancestor edges subtended by `S`. -/
def faithPD (w : E → K) (anc : X → Finset E) (S : Finset X) : K :=
  ∑ e ∈ activeEdges anc S, w e

theorem activeEdges_empty (anc : X → Finset E) :
    activeEdges anc ∅ = ∅ := by
  simp [activeEdges]

theorem activeEdges_mono (anc : X → Finset E) {A B : Finset X} (h : A ⊆ B) :
    activeEdges anc A ⊆ activeEdges anc B :=
  Finset.biUnion_subset_biUnion_of_subset_left anc h

theorem activeEdges_union (anc : X → Finset E) (A B : Finset X) :
    activeEdges anc (A ∪ B) = activeEdges anc A ∪ activeEdges anc B := by
  ext e
  simp only [activeEdges, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨x, hxA | hxB, hxe⟩
    · exact Or.inl ⟨x, hxA, hxe⟩
    · exact Or.inr ⟨x, hxB, hxe⟩
  · rintro (⟨x, hxA, hxe⟩ | ⟨x, hxB, hxe⟩)
    · exact ⟨x, Or.inl hxA, hxe⟩
    · exact ⟨x, Or.inr hxB, hxe⟩

theorem activeEdges_inter_subset (anc : X → Finset E) (A B : Finset X) :
    activeEdges anc (A ∩ B) ⊆ activeEdges anc A ∩ activeEdges anc B := by
  intro e he
  simp only [activeEdges, Finset.mem_biUnion, Finset.mem_inter] at he ⊢
  obtain ⟨x, ⟨hxA, hxB⟩, hxe⟩ := he
  exact ⟨⟨x, hxA, hxe⟩, ⟨x, hxB, hxe⟩⟩

/-- Normalisation: the empty assemblage has zero phylogenetic diversity. -/
theorem faithPD_empty (w : E → K) (anc : X → Finset E) :
    faithPD w anc ∅ = 0 := by
  simp [faithPD, activeEdges_empty]

/-- Nonnegativity of Faith's PD under nonnegative branch lengths. -/
theorem faithPD_nonneg {w : E → K} (hw : ∀ e, 0 ≤ w e) (anc : X → Finset E) (S : Finset X) :
    0 ≤ faithPD w anc S :=
  Finset.sum_nonneg fun e _ => hw e

/-- Monotonicity of Faith's PD (`A ⊆ B → PD(A) ≤ PD(B)`). -/
theorem faithPD_monotone {w : E → K} (hw : ∀ e, 0 ≤ w e) (anc : X → Finset E)
    {A B : Finset X} (hAB : A ⊆ B) :
    faithPD w anc A ≤ faithPD w anc B :=
  Finset.sum_le_sum_of_subset_of_nonneg (activeEdges_mono anc hAB) fun e _ _ => hw e

/-- Polymatroid submodularity of Faith's PD:
`PD(A ∪ B) + PD(A ∩ B) ≤ PD(A) + PD(B)`. -/
theorem faithPD_submodular {w : E → K} (hw : ∀ e, 0 ≤ w e) (anc : X → Finset E)
    (A B : Finset X) :
    faithPD w anc (A ∪ B) + faithPD w anc (A ∩ B) ≤ faithPD w anc A + faithPD w anc B := by
  unfold faithPD
  have hunion :
      ∑ e ∈ activeEdges anc (A ∪ B), w e =
        ∑ e ∈ activeEdges anc A ∪ activeEdges anc B, w e := by
    rw [activeEdges_union]
  have hinter :
      ∑ e ∈ activeEdges anc (A ∩ B), w e ≤
        ∑ e ∈ activeEdges anc A ∩ activeEdges anc B, w e :=
    Finset.sum_le_sum_of_subset_of_nonneg (activeEdges_inter_subset anc A B) fun e _ _ => hw e
  have hmod :
      ∑ e ∈ activeEdges anc A ∪ activeEdges anc B, w e +
          ∑ e ∈ activeEdges anc A ∩ activeEdges anc B, w e =
        ∑ e ∈ activeEdges anc A, w e + ∑ e ∈ activeEdges anc B, w e :=
    Finset.sum_union_inter
  linarith

/-- Diminishing marginal phylogenetic returns when conserving taxon `x` in a larger reserve. -/
theorem faithPD_diminishing_returns {w : E → K} (hw : ∀ e, 0 ≤ w e) (anc : X → Finset E)
    {A B : Finset X} (hAB : A ⊆ B) (x : X) :
    faithPD w anc (insert x B) - faithPD w anc B ≤
      faithPD w anc (insert x A) - faithPD w anc A := by
  by_cases hxB : x ∈ B
  · rw [Finset.insert_eq_of_mem hxB, sub_self]
    have hle : faithPD w anc A ≤ faithPD w anc (insert x A) :=
      faithPD_monotone hw anc (Finset.subset_insert x A)
    linarith
  · have hsub := faithPD_submodular hw anc (insert x A) B
    have hU : insert x A ∪ B = insert x B := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((rfl | hyA) | hyB)
        · exact Or.inl rfl
        · exact Or.inr (hAB hyA)
        · exact Or.inr hyB
      · rintro (rfl | hyB)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hyB
    have hI : insert x A ∩ B = A := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hyA, hyB⟩
        · exact absurd hyB hxB
        · exact hyA
      · intro hyA
        exact ⟨Or.inr hyA, hAB hyA⟩
    rw [hU, hI] at hsub
    linarith

/-- Subadditivity of Faith's PD: `PD(A ∪ B) ≤ PD(A) + PD(B)`. -/
theorem faithPD_subadditive {w : E → K} (hw : ∀ e, 0 ≤ w e) (anc : X → Finset E)
    (A B : Finset X) :
    faithPD w anc (A ∪ B) ≤ faithPD w anc A + faithPD w anc B := by
  have hsub := faithPD_submodular hw anc A B
  have hnn := faithPD_nonneg hw anc (A ∩ B)
  linarith

end FaithPD

end CategoricalEcologyProofs
