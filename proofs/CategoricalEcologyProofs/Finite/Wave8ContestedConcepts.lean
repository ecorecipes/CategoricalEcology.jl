import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CategoricalEcologyProofs.Finite.Wave8ContestedConcepts

Formal Lean 4.30 verification of **Conception Presheaves, Conceptual Slippage as Broken
Naturality, and Global Sections as Conception-Unanimous Decisions**, operationalising
Newman & Peres-Neto (2026, *Ecological Monographs*, `10.1002/ecm.70098`, Fig. 3):

1. `actionSlippage_nonneg`, `slippage_nonneg`, `pairSlippage_self`,
   `pairSlippage_eq_zero_iff_subset`: pairwise conceptual slippage `Δ_{c₁ → c₂}` is always
   nonnegative, vanishes on the diagonal, and vanishes iff `argmax U_{c₁} ⊆ argmax U_{c₂}`.
2. `isGlobalSection_iff_forall_le`, `global_section_iff_zero_slippage_all`,
   `global_section_of_all_pairSlippage_zero`, `monotone_transform_zero_slippage`:
   an action `a*` is a global section `a* ∈ ⋂_c argmax U_c` if and only if its slippage
   into every conception `c` is identically zero; monotone representational transforms
   introduce zero conceptual slippage.
3. `actionSlippage_le_range`, `slippage_bounded_by_range`, `slippage_triangle_inequality`,
   `slippage_le_two_sup_dist`, `conceptionSupDist_triangle`, `slippage_triangle_sup_dist`:
   slippage is bounded by the target conception's payoff range and by `2 d_∞`, obeys an
   exact triangle inequality along 1-Lipschitz monotone restriction refinements, and obeys
   a universal Lawvere sup-metric triangle bound.
4. `nonneg_combination_preserves_global_section`, `convex_conception_preserves_global_section`:
   any global section remains optimal under every convex combination of conceptions.
5. `strict_trolley_no_global_section`: constructive witness of Newman & Peres-Neto's
   conservation trolley problem (2 sites, 2 conceptions with strictly opposite rankings)
   having an empty global-section set and strictly positive bidirectional slippage (`= 6`).
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs

open Finset

section ConceptionPresheaf

/-- Nonemptiness witness for `Fin m` when `0 < m`. -/
def actionsNonempty {m : ℕ} (hm : 0 < m) : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- Maximum utility achieved by conception `c` across all candidate actions `Fin m`. -/
def conceptionMax {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k) : ℚ :=
  Finset.univ.sup' (actionsNonempty hm) (U c)

/-- Minimum utility achieved by conception `c` across all candidate actions `Fin m`. -/
def conceptionMin {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k) : ℚ :=
  Finset.univ.inf' (actionsNonempty hm) (U c)

/-- Payoff spread `max_a U_c(a) - min_a U_c(a)` of conception `c`. -/
def conceptionRange {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k) : ℚ :=
  conceptionMax U hm c - conceptionMin U hm c

/-- Optimality regret (action-level conceptual slippage) of choosing action `a` when
evaluated under conception `c`: `max_{a'} U_c(a') - U_c(a)`. -/
def actionSlippage {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c : Fin k) (a : Fin m) : ℚ :=
  conceptionMax U hm c - U c a

/-- Optimal-action subpresheaf fibre `argmax_a U_c(a)` at conception `c`. -/
def argmaxSet {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun a => U c a = conceptionMax U hm c

/-- Every finite nonempty action set admits at least one optimal action under conception `c`. -/
theorem argmaxSet_nonempty {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k) :
    (argmaxSet U hm c).Nonempty := by
  rcases Finset.exists_mem_eq_sup' (actionsNonempty hm) (U c) with ⟨a, _, ha⟩
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.symm⟩⟩

/-- Exact worst-case broken-naturality **conceptual slippage** defect along directed
restriction `c₁ → c₂`:
`Δ_{c₁ → c₂} = max_{a* ∈ argmax U_{c₁}} (max_a U_{c₂}(a) - U_{c₂}(a*))`. -/
def pairSlippage {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k) : ℚ :=
  (argmaxSet U hm c₁).sup' (argmaxSet_nonempty U hm c₁) (fun a => actionSlippage U hm c₂ a)

/-- An action `a` is a **global section** of the optimal-action subpresheaf if it is
simultaneously optimal under every conception `c : Fin k`. -/
def IsGlobalSection {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (a : Fin m) : Prop :=
  ∀ c : Fin k, a ∈ argmaxSet U hm c

instance {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (a : Fin m) :
    Decidable (IsGlobalSection U hm a) := by
  unfold IsGlobalSection
  infer_instance

/-- Uniform sup-distance `d_∞(c₁, c₂) = max_a |U_{c₁}(a) - U_{c₂}(a)|` between two
conception evaluation functors. -/
def conceptionSupDist {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k) : ℚ :=
  Finset.univ.sup' (actionsNonempty hm) (fun a => |U c₁ a - U c₂ a|)

/-- Convex/linear blended conception evaluation `U_w(a) = ∑_c w_c U_c(a)`. -/
def convexConceptionScore {k m : ℕ} (U : Fin k → Fin m → ℚ) (w : Fin k → ℚ) (a : Fin m) : ℚ :=
  ∑ c : Fin k, w c * U c a

/-! ### 1. Nonnegativity, diagonal vanishing & subpresheaf inclusion -/

/-- Every action has nonnegative slippage into any conception `c`. -/
theorem actionSlippage_nonneg {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c : Fin k) (a : Fin m) :
    0 ≤ actionSlippage U hm c a := by
  unfold actionSlippage conceptionMax
  have hle : U c a ≤ Finset.univ.sup' (actionsNonempty hm) (U c) :=
    Finset.le_sup' (U c) (Finset.mem_univ a)
  linarith

/-- Conceptual slippage `Δ_{c₁ → c₂}` between any two conceptions is always nonnegative. -/
theorem slippage_nonneg {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k) :
    0 ≤ pairSlippage U hm c₁ c₂ := by
  rcases argmaxSet_nonempty U hm c₁ with ⟨a, ha⟩
  have h1 : 0 ≤ actionSlippage U hm c₂ a := actionSlippage_nonneg U hm c₂ a
  have h2 : actionSlippage U hm c₂ a ≤ pairSlippage U hm c₁ c₂ :=
    Finset.le_sup' (fun x => actionSlippage U hm c₂ x) ha
  exact le_trans h1 h2

/-- Self-slippage along any identity morphism `c → c` vanishes identically. -/
theorem pairSlippage_self {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k) :
    pairSlippage U hm c c = 0 := by
  apply le_antisymm
  · unfold pairSlippage
    refine Finset.sup'_le _ _ fun a ha => ?_
    have hEq : U c a = conceptionMax U hm c := (Finset.mem_filter.mp ha).2
    unfold actionSlippage
    linarith
  · exact slippage_nonneg U hm c c

/-- Pairwise conceptual slippage `Δ_{c₁ → c₂}` vanishes if and only if every optimal action
of `c₁` remains optimal under `c₂` (exact optimal-subpresheaf naturality). -/
theorem pairSlippage_eq_zero_iff_subset {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c₁ c₂ : Fin k) :
    pairSlippage U hm c₁ c₂ = 0 ↔ argmaxSet U hm c₁ ⊆ argmaxSet U hm c₂ := by
  constructor
  · intro hzero a ha
    have hle : actionSlippage U hm c₂ a ≤ 0 := by
      rw [← hzero]
      exact Finset.le_sup' (fun x => actionSlippage U hm c₂ x) ha
    have hnn : 0 ≤ actionSlippage U hm c₂ a := actionSlippage_nonneg U hm c₂ a
    have heq : actionSlippage U hm c₂ a = 0 := le_antisymm hle hnn
    unfold actionSlippage at heq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    linarith
  · intro hsub
    apply le_antisymm
    · unfold pairSlippage
      refine Finset.sup'_le _ _ fun a ha => ?_
      have ha2 : a ∈ argmaxSet U hm c₂ := hsub ha
      have hEq : U c₂ a = conceptionMax U hm c₂ := (Finset.mem_filter.mp ha2).2
      unfold actionSlippage
      linarith
    · exact slippage_nonneg U hm c₁ c₂

/-! ### 2. Global sections & zero conceptual slippage -/

/-- Characterisation of global sections as universal maximisers across all conceptions. -/
theorem isGlobalSection_iff_forall_le {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (aStar : Fin m) :
    IsGlobalSection U hm aStar ↔ ∀ c : Fin k, ∀ a : Fin m, U c a ≤ U c aStar := by
  constructor
  · intro hgs c a
    have hEq : U c aStar = conceptionMax U hm c := (Finset.mem_filter.mp (hgs c)).2
    have hle : U c a ≤ conceptionMax U hm c := Finset.le_sup' (U c) (Finset.mem_univ a)
    linarith
  · intro hmax c
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ aStar, ?_⟩
    apply le_antisymm
    · exact Finset.le_sup' (U c) (Finset.mem_univ aStar)
    · unfold conceptionMax
      exact Finset.sup'_le _ _ fun a _ => hmax c a

/-- Fundamental equivalence: an action `a*` is a global section (`a* ∈ ⋂_c argmax U_c`)
if and only if it incurs zero conceptual slippage into every conception `c`. -/
theorem global_section_iff_zero_slippage_all {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (aStar : Fin m) :
    IsGlobalSection U hm aStar ↔ ∀ c : Fin k, actionSlippage U hm c aStar = 0 := by
  constructor
  · intro hgs c
    have hEq : U c aStar = conceptionMax U hm c := (Finset.mem_filter.mp (hgs c)).2
    unfold actionSlippage
    linarith
  · intro hzero c
    have h := hzero c
    unfold actionSlippage at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ aStar, ?_⟩
    linarith

/-- If pairwise conceptual slippage vanishes across all pairs of conceptions (when at least
one conception exists), then every optimal action of any conception is a global section. -/
theorem global_section_of_all_pairSlippage_zero {k m : ℕ} (U : Fin k → Fin m → ℚ)
    (hm : 0 < m) (c₀ : Fin k)
    (hzero : ∀ c₁ c₂ : Fin k, pairSlippage U hm c₁ c₂ = 0) :
    ∀ aStar ∈ argmaxSet U hm c₀, IsGlobalSection U hm aStar := by
  intro aStar ha c
  have hsub : argmaxSet U hm c₀ ⊆ argmaxSet U hm c :=
    (pairSlippage_eq_zero_iff_subset U hm c₀ c).mp (hzero c₀ c)
  exact hsub ha

/-- Monotone representational transformations introduce zero conceptual slippage: whenever
`U_{c₂}` weakly preserves the action preorder of `U_{c₁}`, `Δ_{c₁ → c₂} = 0`. -/
theorem monotone_transform_zero_slippage {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c₁ c₂ : Fin k)
    (hmono : ∀ a b : Fin m, U c₁ a ≤ U c₁ b → U c₂ a ≤ U c₂ b) :
    pairSlippage U hm c₁ c₂ = 0 := by
  rw [pairSlippage_eq_zero_iff_subset]
  intro a ha
  have hEq : U c₁ a = conceptionMax U hm c₁ := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
  apply le_antisymm
  · exact Finset.le_sup' (U c₂) (Finset.mem_univ a)
  · unfold conceptionMax
    refine Finset.sup'_le _ _ fun b _ => ?_
    have hb : U c₁ b ≤ U c₁ a := by
      have hsup : U c₁ b ≤ conceptionMax U hm c₁ := Finset.le_sup' (U c₁) (Finset.mem_univ b)
      linarith
    exact hmono b a hb

/-! ### 3. Range bounds & triangle inequalities -/

/-- Action-level slippage into conception `c` is bounded above by the payoff range of `c`. -/
theorem actionSlippage_le_range {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c : Fin k) (a : Fin m) :
    actionSlippage U hm c a ≤ conceptionRange U hm c := by
  unfold actionSlippage conceptionRange conceptionMin
  have hmin : Finset.univ.inf' (actionsNonempty hm) (U c) ≤ U c a :=
    Finset.inf'_le (U c) (Finset.mem_univ a)
  linarith

/-- Pairwise conceptual slippage `Δ_{c₁ → c₂}` is bounded above by the target conception's
payoff range `max_a U_{c₂}(a) - min_a U_{c₂}(a)`. -/
theorem slippage_bounded_by_range {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c₁ c₂ : Fin k) :
    pairSlippage U hm c₁ c₂ ≤ conceptionRange U hm c₂ := by
  unfold pairSlippage
  exact Finset.sup'_le _ _ fun a _ => actionSlippage_le_range U hm c₂ a

/-- Triangle inequality along gap-contractive monotone restriction refinements: whenever
`c₂ → c₃` does not expand upward utility gaps (`U_{c₂}(a) ≤ U_{c₂}(b) → U_{c₃}(b) - U_{c₃}(a) ≤ U_{c₂}(b) - U_{c₂}(a)`),
conceptual slippage is subadditive: `Δ_{c₁ → c₃} ≤ Δ_{c₁ → c₂} + Δ_{c₂ → c₃}`. -/
theorem slippage_triangle_inequality {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c₁ c₂ c₃ : Fin k)
    (hmono : ∀ a b : Fin m, U c₂ a ≤ U c₂ b → U c₃ b - U c₃ a ≤ U c₂ b - U c₂ a) :
    pairSlippage U hm c₁ c₃ ≤ pairSlippage U hm c₁ c₂ + pairSlippage U hm c₂ c₃ := by
  rcases argmaxSet_nonempty U hm c₂ with ⟨a₂, ha₂⟩
  have hmax2 : U c₂ a₂ = conceptionMax U hm c₂ := (Finset.mem_filter.mp ha₂).2
  have h23 : actionSlippage U hm c₃ a₂ ≤ pairSlippage U hm c₂ c₃ :=
    Finset.le_sup' (fun x => actionSlippage U hm c₃ x) ha₂
  refine Finset.sup'_le (argmaxSet_nonempty U hm c₁) _ fun a₁ ha₁ => ?_
  have h12 : actionSlippage U hm c₂ a₁ ≤ pairSlippage U hm c₁ c₂ :=
    Finset.le_sup' (fun x => actionSlippage U hm c₂ x) ha₁
  have hle2 : U c₂ a₁ ≤ U c₂ a₂ := by
    have hsup : U c₂ a₁ ≤ conceptionMax U hm c₂ := Finset.le_sup' (U c₂) (Finset.mem_univ a₁)
    linarith
  have hgap : U c₃ a₂ - U c₃ a₁ ≤ U c₂ a₂ - U c₂ a₁ := hmono a₁ a₂ hle2
  unfold actionSlippage at h12 h23 ⊢
  linarith

/-- Universal sup-distance bound: `Δ_{c₁ → c₂} ≤ 2 · d_∞(c₁, c₂)`. -/
theorem slippage_le_two_sup_dist {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c₁ c₂ : Fin k) :
    pairSlippage U hm c₁ c₂ ≤ 2 * conceptionSupDist U hm c₁ c₂ := by
  rcases argmaxSet_nonempty U hm c₂ with ⟨a₂, ha₂⟩
  have hmax2 : U c₂ a₂ = conceptionMax U hm c₂ := (Finset.mem_filter.mp ha₂).2
  have hd_a2 : |U c₁ a₂ - U c₂ a₂| ≤ conceptionSupDist U hm c₁ c₂ :=
    Finset.le_sup' (fun x => |U c₁ x - U c₂ x|) (Finset.mem_univ a₂)
  have hbound2 : U c₂ a₂ - U c₁ a₂ ≤ conceptionSupDist U hm c₁ c₂ := by
    have habs := (abs_le.mp hd_a2).1
    linarith
  unfold pairSlippage
  refine Finset.sup'_le _ _ fun a₁ ha₁ => ?_
  have hmax1 : U c₁ a₁ = conceptionMax U hm c₁ := (Finset.mem_filter.mp ha₁).2
  have h1_ge_2 : U c₁ a₂ ≤ U c₁ a₁ := by
    have hsup : U c₁ a₂ ≤ conceptionMax U hm c₁ := Finset.le_sup' (U c₁) (Finset.mem_univ a₂)
    linarith
  have hd_a1 : |U c₁ a₁ - U c₂ a₁| ≤ conceptionSupDist U hm c₁ c₂ :=
    Finset.le_sup' (fun x => |U c₁ x - U c₂ x|) (Finset.mem_univ a₁)
  have hbound1 : U c₁ a₁ - U c₂ a₁ ≤ conceptionSupDist U hm c₁ c₂ := (abs_le.mp hd_a1).2
  unfold actionSlippage
  linarith

/-- Lawvere metric triangle inequality for the uniform conception distance `d_∞`. -/
theorem conceptionSupDist_triangle {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c₁ c₂ c₃ : Fin k) :
    conceptionSupDist U hm c₁ c₃ ≤
      conceptionSupDist U hm c₁ c₂ + conceptionSupDist U hm c₂ c₃ := by
  unfold conceptionSupDist
  refine Finset.sup'_le _ _ fun a _ => ?_
  have h1 : |U c₁ a - U c₂ a| ≤ Finset.univ.sup' (actionsNonempty hm) (fun x => |U c₁ x - U c₂ x|) :=
    Finset.le_sup' (fun x => |U c₁ x - U c₂ x|) (Finset.mem_univ a)
  have h2 : |U c₂ a - U c₃ a| ≤ Finset.univ.sup' (actionsNonempty hm) (fun x => |U c₂ x - U c₃ x|) :=
    Finset.le_sup' (fun x => |U c₂ x - U c₃ x|) (Finset.mem_univ a)
  have htri : |U c₁ a - U c₃ a| ≤ |U c₁ a - U c₂ a| + |U c₂ a - U c₃ a| := by
    have hsub : U c₁ a - U c₃ a = (U c₁ a - U c₂ a) + (U c₂ a - U c₃ a) := by ring
    rw [hsub]
    exact abs_add_le _ _
  linarith

/-- Combined universal Lawvere triangle bound on conceptual slippage:
`Δ_{c₁ → c₃} ≤ 2 d_∞(c₁, c₂) + 2 d_∞(c₂, c₃)`. -/
theorem slippage_triangle_sup_dist {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m)
    (c₁ c₂ c₃ : Fin k) :
    pairSlippage U hm c₁ c₃ ≤
      2 * conceptionSupDist U hm c₁ c₂ + 2 * conceptionSupDist U hm c₂ c₃ := by
  have h1 := slippage_le_two_sup_dist U hm c₁ c₃
  have h2 := conceptionSupDist_triangle U hm c₁ c₂ c₃
  linarith

/-! ### 4. Convex stability of global sections -/

/-- Any nonnegative linear combination of conceptions preserves optimality of a global section. -/
theorem nonneg_combination_preserves_global_section {k m : ℕ}
    {U : Fin k → Fin m → ℚ} {hm : 0 < m} {aStar : Fin m} {w : Fin k → ℚ}
    (hgs : IsGlobalSection U hm aStar)
    (hw_nn : ∀ c : Fin k, 0 ≤ w c) :
    ∀ a : Fin m, convexConceptionScore U w a ≤ convexConceptionScore U w aStar := by
  have hmax := (isGlobalSection_iff_forall_le U hm aStar).mp hgs
  intro a
  unfold convexConceptionScore
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hmax c a) (hw_nn c)

/-- Convex stability of conception-unanimous decisions: any global section remains optimal
under every convex combination of conceptions (`w_c ≥ 0`, `∑_c w_c = 1`), and its blended
score respects every uniform lower bound `lo ≤ U_c(a*)`. -/
theorem convex_conception_preserves_global_section {k m : ℕ}
    {U : Fin k → Fin m → ℚ} {hm : 0 < m} {aStar : Fin m} {w : Fin k → ℚ}
    (hgs : IsGlobalSection U hm aStar)
    (hw_nn : ∀ c : Fin k, 0 ≤ w c)
    (hw_sum : ∑ c : Fin k, w c = 1) :
    (∀ a : Fin m, convexConceptionScore U w a ≤ convexConceptionScore U w aStar) ∧
    (∀ lo : ℚ, (∀ c : Fin k, lo ≤ U c aStar) → lo ≤ convexConceptionScore U w aStar) := by
  refine ⟨nonneg_combination_preserves_global_section hgs hw_nn, ?_⟩
  intro lo hlo
  unfold convexConceptionScore
  calc
    lo = (∑ c : Fin k, w c) * lo := by rw [hw_sum, one_mul]
    _ = ∑ c : Fin k, w c * lo := Finset.sum_mul _ _ _
    _ ≤ ∑ c : Fin k, w c * U c aStar :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hlo c) (hw_nn c)

/-! ### 5. Conservation trolley counterexample (Newman & Peres-Neto, 2026, Fig. 1 & Fig. 3) -/

/-- Constructive 2-site × 2-conception conservation trolley payoff matrix:
conception 0 (taxonomic richness) ranks site 0 (`10`) strictly above site 1 (`4`),
whereas conception 1 (Simpson evenness) ranks site 1 (`8`) strictly above site 0 (`2`). -/
def trolleyPayoffs : Fin 2 → Fin 2 → ℚ
  | ⟨0, _⟩, ⟨0, _⟩ => 10
  | ⟨0, _⟩, ⟨1, _⟩ => 4
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 8

/-- Constructive witness of Newman & Peres-Neto's conservation trolley problem: no global
section exists across the two rival conceptions, and directional conceptual slippage is
strictly positive (`= 6`) in both directions. -/
theorem strict_trolley_no_global_section :
    (¬ ∃ a : Fin 2, IsGlobalSection trolleyPayoffs (by decide) a) ∧
    0 < pairSlippage trolleyPayoffs (by decide) 0 1 ∧
    0 < pairSlippage trolleyPayoffs (by decide) 1 0 ∧
    pairSlippage trolleyPayoffs (by decide) 0 1 = 6 ∧
    pairSlippage trolleyPayoffs (by decide) 1 0 = 6 := by
  have h00 : trolleyPayoffs 0 0 = 10 := rfl
  have h01 : trolleyPayoffs 0 1 = 4 := rfl
  have h10 : trolleyPayoffs 1 0 = 2 := rfl
  have h11 : trolleyPayoffs 1 1 = 8 := rfl
  have hmax0 : conceptionMax trolleyPayoffs (by decide) 0 = 10 := by
    apply le_antisymm
    · unfold conceptionMax
      refine Finset.sup'_le _ _ fun a _ => ?_
      fin_cases a
      · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, h00]
      · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, h01]; norm_num
    · have hle := Finset.le_sup' (trolleyPayoffs 0) (Finset.mem_univ (0 : Fin 2))
      simp [conceptionMax, h00] at hle ⊢
  have hmax1 : conceptionMax trolleyPayoffs (by decide) 1 = 8 := by
    apply le_antisymm
    · unfold conceptionMax
      refine Finset.sup'_le _ _ fun a _ => ?_
      fin_cases a
      · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, h10]; norm_num
      · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, h11]
    · have hle := Finset.le_sup' (trolleyPayoffs 1) (Finset.mem_univ (1 : Fin 2))
      simp [conceptionMax, h11] at hle ⊢
  have h0_mem : (0 : Fin 2) ∈ argmaxSet trolleyPayoffs (by decide) 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩
    rw [h00, hmax0]
  have h1_mem : (1 : Fin 2) ∈ argmaxSet trolleyPayoffs (by decide) 1 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ?_⟩
    rw [h11, hmax1]
  have hs01 : pairSlippage trolleyPayoffs (by decide) 0 1 = 6 := by
    apply le_antisymm
    · unfold pairSlippage
      refine Finset.sup'_le _ _ fun a ha => ?_
      have hEq : trolleyPayoffs 0 a = 10 := by
        rw [← hmax0]
        exact (Finset.mem_filter.mp ha).2
      fin_cases a
      · unfold actionSlippage
        rw [hmax1, show (⟨0, _⟩ : Fin 2) = 0 from rfl, h10]
        norm_num
      · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, h01] at hEq
        norm_num at hEq
    · unfold pairSlippage
      have hle := Finset.le_sup'
        (fun x => actionSlippage trolleyPayoffs (by decide) 1 x) h0_mem
      have hval : actionSlippage trolleyPayoffs (by decide) 1 0 = 6 := by
        unfold actionSlippage
        rw [hmax1, h10]
        norm_num
      linarith
  have hs10 : pairSlippage trolleyPayoffs (by decide) 1 0 = 6 := by
    apply le_antisymm
    · unfold pairSlippage
      refine Finset.sup'_le _ _ fun a ha => ?_
      have hEq : trolleyPayoffs 1 a = 8 := by
        rw [← hmax1]
        exact (Finset.mem_filter.mp ha).2
      fin_cases a
      · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, h10] at hEq
        norm_num at hEq
      · unfold actionSlippage
        rw [hmax0, show (⟨1, _⟩ : Fin 2) = 1 from rfl, h01]
        norm_num
    · unfold pairSlippage
      have hle := Finset.le_sup'
        (fun x => actionSlippage trolleyPayoffs (by decide) 0 x) h1_mem
      have hval : actionSlippage trolleyPayoffs (by decide) 0 1 = 6 := by
        unfold actionSlippage
        rw [hmax0, h01]
        norm_num
      linarith
  refine ⟨?_, ?_, ?_, hs01, hs10⟩
  · rintro ⟨a, ha⟩
    have hle := (isGlobalSection_iff_forall_le trolleyPayoffs (by decide) a).mp ha
    fin_cases a
    · have h1 := hle 1 1
      rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, h10, h11] at h1
      norm_num at h1
    · have h0 := hle 0 0
      rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, h00, h01] at h0
      norm_num at h0
  · rw [hs01]; norm_num
  · rw [hs10]; norm_num

end ConceptionPresheaf

end CategoricalEcologyProofs
