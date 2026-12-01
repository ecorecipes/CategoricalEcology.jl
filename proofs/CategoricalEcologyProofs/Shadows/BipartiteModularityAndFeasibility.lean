import CategoricalEcologyProofs.Finite.BipartiteNetworks

/-!
# SA-Pass shadow module: Bipartite modularity null-model balance, feasibility cone & NODF

Claim `ce.bipartite-modularity-feasibility`, from `row_sum_barber_zero`,
`col_sum_barber_zero`, `total_sum_barber_zero`, `barberModularity_trivial_zero`,
`barberModularity_bounds`, `barberModularity_abs_le_one`, `feasibleCone_pos_cone`,
`feasibleCone_convex`, `nodfPair_eq_zero_of_le`, `nodfPair_mem_Icc`, and
`nodfPair_eq_one_of_subset`.

Every atomic shadow unfolds `barberMatrix`, `barberModularity`, `IsFeasibleEq`, and
`nodfPair` directly into explicit finite sums and cardinalities.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.BipartiteModularityAndFeasibility

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  (∀ {R C K : Type} [Fintype R] [Fintype C]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : R → C → K),
    totalWeight A ≠ 0 →
      (∀ i : R, ∑ j : C, barberMatrix A i j = 0) ∧
      (∀ j : C, ∑ i : R, barberMatrix A i j = 0) ∧
      (∑ i : R, ∑ j : C, barberMatrix A i j = 0)) ∧
  (∀ {R C M K : Type} [Fintype R] [Fintype C] [DecidableEq M]
      [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : R → C → K),
    (totalWeight A ≠ 0 → ∀ g : M, barberModularity A (fun _ => g) (fun _ => g) = 0) ∧
    ((∀ i j, 0 ≤ A i j) → 0 < totalWeight A → ∀ (cR : R → M) (cC : C → M),
      (-1 ≤ barberModularity A cR cC ∧ barberModularity A cR cC ≤ 1) ∧
      |barberModularity A cR cC| ≤ 1)) ∧
  (∀ {S K : Type} [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (M : S → S → K) (r₁ r₂ : S → K),
    IsFeasibleEq M r₁ → IsFeasibleEq M r₂ →
      (∀ a b : K, 0 < a → 0 < b → IsFeasibleEq M (fun i => a * r₁ i + b * r₂ i)) ∧
      (∀ t : K, 0 ≤ t → t ≤ 1 → IsFeasibleEq M (fun i => t * r₁ i + (1 - t) * r₂ i))) ∧
  (∀ {R C K : Type} [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (A : R → C → Bool) (i j : R),
    (rowDegree A i ≤ rowDegree A j → nodfPair (K := K) A i j = 0) ∧
    (0 ≤ nodfPair (K := K) A i j ∧ nodfPair (K := K) A i j ≤ 1) ∧
    (rowDegree A j < rowDegree A i → 0 < rowDegree A j →
      (∀ c : C, A j c = true → A i c = true) → nodfPair (K := K) A i j = 1))

/-- Barber null-model balance: row sums, column sums, and total sum of
`A i j - k_i d_j / m` vanish identically whenever `m ≠ 0`. -/
abbrev Shadow1 : Prop :=
  ∀ {R C K : Type} [Fintype R] [Fintype C]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : R → C → K),
    (∑ i : R, ∑ j : C, A i j) ≠ 0 →
      (∀ i : R, ∑ j : C, (A i j - (∑ j' : C, A i j') * (∑ i' : R, A i' j) /
        (∑ i' : R, ∑ j' : C, A i' j')) = 0) ∧
      (∀ j : C, ∑ i : R, (A i j - (∑ j' : C, A i j') * (∑ i' : R, A i' j) /
        (∑ i' : R, ∑ j' : C, A i' j')) = 0) ∧
      (∑ i : R, ∑ j : C, (A i j - (∑ j' : C, A i j') * (∑ i' : R, A i' j) /
        (∑ i' : R, ∑ j' : C, A i' j')) = 0)

/-- Trivial single-module partition has `Q_B = 0`, and every partition of a nonnegative
positive-weight bipartite matrix satisfies `-1 ≤ Q_B ≤ 1` (`|Q_B| ≤ 1`). -/
abbrev Shadow2 : Prop :=
  ∀ {R C M K : Type} [Fintype R] [Fintype C] [DecidableEq M]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : R → C → K),
    ((∑ i : R, ∑ j : C, A i j) ≠ 0 → ∀ g : M,
      (∑ i : R, ∑ j : C, if g = g then barberMatrix A i j else 0) /
        (∑ i : R, ∑ j : C, A i j) = 0) ∧
    ((∀ i j, 0 ≤ A i j) → 0 < (∑ i : R, ∑ j : C, A i j) → ∀ (cR : R → M) (cC : C → M),
      (-1 ≤ (∑ i : R, ∑ j : C, if cR i = cC j then barberMatrix A i j else 0) /
          (∑ i : R, ∑ j : C, A i j) ∧
        (∑ i : R, ∑ j : C, if cR i = cC j then barberMatrix A i j else 0) /
          (∑ i : R, ∑ j : C, A i j) ≤ 1) ∧
      |(∑ i : R, ∑ j : C, if cR i = cC j then barberMatrix A i j else 0) /
          (∑ i : R, ∑ j : C, A i j)| ≤ 1)

/-- Positive conic closure and convexity of the linear mutualistic feasibility domain
`{r | ∃ x > 0, M x = r}`. -/
abbrev Shadow3 : Prop :=
  ∀ {S K : Type} [Fintype S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : S → S → K) (r₁ r₂ : S → K),
    (∃ x₁ : S → K, (∀ i, 0 < x₁ i) ∧ ∀ i, ∑ j : S, M i j * x₁ j = r₁ i) →
    (∃ x₂ : S → K, (∀ i, 0 < x₂ i) ∧ ∀ i, ∑ j : S, M i j * x₂ j = r₂ i) →
      (∀ a b : K, 0 < a → 0 < b →
        ∃ x : S → K, (∀ i, 0 < x i) ∧ ∀ i, ∑ j : S, M i j * x j = a * r₁ i + b * r₂ i) ∧
      (∀ t : K, 0 ≤ t → t ≤ 1 →
        ∃ x : S → K, (∀ i, 0 < x i) ∧ ∀ i, ∑ j : S, M i j * x j = t * r₁ i + (1 - t) * r₂ i)

/-- Pairwise binary NODF nestedness score lies in `[0, 1]`, vanishes whenever `k_i ≤ k_j`,
and attains `1` under strict nestedness `N(j) ⊆ N(i)` with `0 < k_j < k_i`. -/
abbrev Shadow4 : Prop :=
  ∀ {R C K : Type} [Fintype C] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : R → C → Bool) (i j : R),
    let ki := (Finset.univ.filter fun c : C => A i c = true).card
    let kj := (Finset.univ.filter fun c : C => A j c = true).card
    let ov := (Finset.univ.filter fun c : C => A i c = true ∧ A j c = true).card
    let score : K := if kj < ki ∧ 0 < kj then (ov : K) / (kj : K) else 0
    (ki ≤ kj → score = 0) ∧
    (0 ≤ score ∧ score ≤ 1) ∧
    (kj < ki → 0 < kj → (∀ c : C, A j c = true → A i c = true) → score = 1)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-Pass anchor: `BipartiteNetworks.lean` proves `Candidate` as stated. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R C K _ _ _ _ _ A hm
    exact ⟨row_sum_barber_zero hm, col_sum_barber_zero hm, total_sum_barber_zero hm⟩
  · intro R C M K _ _ _ _ _ _ A
    exact ⟨fun hm g => barberModularity_trivial_zero hm g,
           fun hA hm cR cC => ⟨barberModularity_bounds hA hm cR cC,
                               barberModularity_abs_le_one hA hm cR cC⟩⟩
  · intro S K _ _ _ _ M r₁ r₂ h₁ h₂
    exact ⟨fun _ _ ha hb => feasibleCone_pos_cone h₁ h₂ ha hb,
           fun _ ht0 ht1 => feasibleCone_convex h₁ h₂ ht0 ht1⟩
  · intro R C K _ _ _ _ A i j
    exact ⟨fun hle => nodfPair_eq_zero_of_le A hle,
           nodfPair_mem_Icc A i j,
           fun hdeg hpos hsub => nodfPair_eq_one_of_subset A hdeg hpos hsub⟩

end CategoricalEcologyProofs.Shadows.BipartiteModularityAndFeasibility
