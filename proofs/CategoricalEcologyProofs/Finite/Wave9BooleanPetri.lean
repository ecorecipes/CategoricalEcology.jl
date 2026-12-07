import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CategoricalEcologyProofs.Finite.Wave9BooleanPetri

Formal Lean 4.30 verification of the exact commuting functor square
`MassAction ∘ F_Petri^minterm = BooleCube` (Gaucherel & Pommereau 2019; Baez & Pollard
2017; Wittmann et al. 2009) and its dynamical/monotone invariants:

1. `petri_complementary_pinvariant`: every complementary-place minterm transition changes
   `(i_off, i_on)` by `(-1, +1)` or `(+1, -1)` and leaves all catalyst places unchanged,
   preserving `m_off + m_on` identically.
2. `minterm_partition_of_unity`:
   `∑_{b ∈ {0,1}^d} ∏_r (if b r then x r else 1 - x r) = 1` over `ℚ`.
3. `mass_action_minterm_eq_boolecube` & `petri_mass_action_eq_boolecube`: on the invariant
   simplex `x_i + x̄_i = 1`, the exact Baez–Pollard mass-action vector field of the
   complementary-place minterm Petri net equals the canonical BooleCube vector field
   `((1 - x_i) P_{B_i}(x) - x_i (1 - P_{B_i}(x))) / τ_i = (P_{B_i}(x) - x_i) / τ_i`.
4. `boolecube_vertex_fixed_point_iff`: at every Boolean corner `b ∈ {0, 1}^n`,
   `B_i(b) = b_i ↔ (P_{B_i}(b) - b_i) / τ_i = 0` for `τ_i > 0`.
5. `trap_space_face_invariant`: if a trap space fixes coordinate `i` to `false` (resp. `true`)
   for all completions of free coordinates, then `P_{B_i}(x) = 0` (resp. `1`) on the entire
   continuous trap-space face (Schwieger et al. 2018).
6. `not_cycle_smooth_fixed_point`: constructive witness that the 1-variable `NOT` rule
   `B(b) = !b` has NO Boolean fixed point yet its canonical BooleCube `1 - 2x` has a unique
   equilibrium at `x* = 1/2` with negative slope `-2 < 0`.
7. `unate_positive_partial_nonneg` & `unate_negative_partial_nonpos`: monotone
   nondecreasing (resp. nonincreasing) Boolean dependence in coordinate `j` implies
   multilinear partial derivative `∂P_B / ∂x_j ≥ 0` (resp. `≤ 0`) on `[0, 1]^d`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs

open Finset

section BooleanPetri

/-- Canonical rational embedding of a Boolean value (`false ↦ 0`, `true ↦ 1`). -/
def boolToRat (b : Bool) : ℚ := if b then 1 else 0

/-- Canonical rational corner `b ∈ {0, 1}^n` in `[0, 1]^n`. -/
def vertexRat {n : ℕ} (b : Fin n → Bool) : Fin n → ℚ := fun i => boolToRat (b i)

/-- Complementary-place marking `m((i, false)) = 1 - x_i`, `m((i, true)) = x_i`. -/
def compMarking {n : ℕ} (x : Fin n → ℚ) : Fin n × Bool → ℚ
  | (i, false) => 1 - x i
  | (i, true) => x i

/-- Input arc multiplicity `I_{p, t}` of the complementary-place minterm Petri transition
for target variable `i`, truth-table row `row`, and output polarity `active : Bool`
(consuming `(i, !active)` and reading every catalyst `(r, row r)`). -/
def mintermInputMult {n : ℕ} (i : Fin n) (row : Fin n → Bool) (active : Bool)
    (p : Fin n × Bool) : ℕ :=
  (if p = (i, !active) then 1 else 0) + (if row p.1 = p.2 then 1 else 0)

/-- Output arc multiplicity `O_{p, t}` of the complementary-place minterm Petri transition
for target variable `i`, truth-table row `row`, and output polarity `active : Bool`
(producing `(i, active)` and restoring every catalyst `(r, row r)`). -/
def mintermOutputMult {n : ℕ} (i : Fin n) (row : Fin n → Bool) (active : Bool)
    (p : Fin n × Bool) : ℕ :=
  (if p = (i, active) then 1 else 0) + (if row p.1 = p.2 then 1 else 0)

/-- Net stoichiometry `S_{p, t} = O_{p, t} - I_{p, t}` of a complementary-place minterm
Petri transition. -/
def mintermStoich {n : ℕ} (i : Fin n) (row : Fin n → Bool) (active : Bool)
    (p : Fin n × Bool) : ℚ :=
  (mintermOutputMult i row active p : ℚ) - (mintermInputMult i row active p : ℚ)

/-- Multilinear minterm monomial `M_b(x) = ∏_r (if b r then x r else 1 - x r)`. -/
def mintermWeight {d : ℕ} (b : Fin d → Bool) (x : Fin d → ℚ) : ℚ :=
  ∏ r : Fin d, if b r then x r else 1 - x r

/-- Canonical multilinear BooleCube polynomial `P_B(x) = ∑_{B(b) = true} M_b(x)`. -/
def booleCubePoly {d : ℕ} (B : (Fin d → Bool) → Bool) (x : Fin d → ℚ) : ℚ :=
  ∑ b : Fin d → Bool, if B b then mintermWeight b x else 0

/-- Complementary multilinear sum `∑_{B(b) = false} M_b(x)`. -/
def booleCubeComplementPoly {d : ℕ} (B : (Fin d → Bool) → Bool) (x : Fin d → ℚ) : ℚ :=
  ∑ b : Fin d → Bool, if B b then 0 else mintermWeight b x

/-- Canonical BooleCube ODE right-hand side `(P_{B_i}(x) - x_i) / τ_i`. -/
def booleCubeRhs {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool)
    (tau : Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  (booleCubePoly (B i) x - x i) / tau i

/-- Activation-minus-deactivation mass-action right-hand side on the complementary simplex
`((1 - x_i) P_{B_i}(x) - x_i (1 - P_{B_i}(x))) / τ_i`. -/
def mintermMassActionRhs {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool)
    (tau : Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  ((1 - x i) * booleCubePoly (B i) x - x i * booleCubeComplementPoly (B i) x) / tau i

/-- Direct Baez–Pollard mass-action ODE vector field at place `(i, true)` computed directly
from the Petri net's input/output arc multiplicities `mintermInputMult` and `mintermStoich`. -/
def petriMintermRhs {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool)
    (tau : Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j : Fin n, ∑ row : Fin n → Bool,
    (1 / tau j) * mintermStoich j row (B j row) (i, true) *
      ∏ p : Fin n × Bool, (compMarking x p) ^ (mintermInputMult j row (B j row) p)

/-! ### 1. Complementary-place P-invariant conservation -/

/-- Exact net stoichiometry of a complementary-place minterm transition: changes `(i, false)`
and `(i, true)` by `(-1, +1)` (activation) or `(+1, -1)` (deactivation), and leaves every
other place `(j, pol)` (`j ≠ i`) completely unchanged. -/
theorem mintermStoich_values {n : ℕ} (i : Fin n) (row : Fin n → Bool) (active : Bool) :
    (mintermStoich i row active (i, false) = if active then -1 else 1) ∧
    (mintermStoich i row active (i, true) = if active then 1 else -1) ∧
    (∀ (j : Fin n) (pol : Bool), j ≠ i → mintermStoich i row active (j, pol) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mintermStoich mintermOutputMult mintermInputMult
    cases active <;> simp
  · unfold mintermStoich mintermOutputMult mintermInputMult
    cases active <;> simp
  · intro j pol hji
    unfold mintermStoich mintermOutputMult mintermInputMult
    have h1 : (j, pol) ≠ (i, active) := fun h => hji (congrArg Prod.fst h)
    have h2 : (j, pol) ≠ (i, !active) := fun h => hji (congrArg Prod.fst h)
    simp [h1, h2]

/-- **Theorem 1 (`petri_complementary_pinvariant`)**: Every complementary-place minterm
transition has zero net sum across every complementary pair `(j_off, j_on)` and preserves
`m(j, false) + m(j, true)` identically for every marking `m` and firing flux `rate`. -/
theorem petri_complementary_pinvariant {n : ℕ} (i j : Fin n) (row : Fin n → Bool)
    (active : Bool) (m : Fin n × Bool → ℚ) (rate : ℚ) :
    (mintermStoich i row active (j, false) + mintermStoich i row active (j, true) = 0) ∧
    ((m (j, false) + rate * mintermStoich i row active (j, false)) +
      (m (j, true) + rate * mintermStoich i row active (j, true)) =
        m (j, false) + m (j, true)) := by
  have hsum : mintermStoich i row active (j, false) + mintermStoich i row active (j, true) = 0 := by
    by_cases hji : j = i
    · subst hji
      rcases mintermStoich_values j row active with ⟨hf, ht, _⟩
      rw [hf, ht]
      cases active <;> norm_num
    · rcases mintermStoich_values i row active with ⟨_, _, hother⟩
      rw [hother j false hji, hother j true hji]
      norm_num
  refine ⟨hsum, ?_⟩
  calc
    (m (j, false) + rate * mintermStoich i row active (j, false)) +
        (m (j, true) + rate * mintermStoich i row active (j, true))
      = m (j, false) + m (j, true) +
          rate * (mintermStoich i row active (j, false) + mintermStoich i row active (j, true)) := by
        ring
    _ = m (j, false) + m (j, true) := by rw [hsum]; ring

/-! ### 2. Minterm partition of unity & exact MassAction = BooleCube identity -/

/-- **Theorem 2 (`minterm_partition_of_unity`)**: The `2^d` multilinear minterm monomials
form an exact partition of unity over `ℚ` for every `x : Fin d → ℚ`. -/
theorem minterm_partition_of_unity (d : ℕ) (x : Fin d → ℚ) :
    ∑ b : Fin d → Bool, mintermWeight b x = 1 := by
  unfold mintermWeight
  rw [← Fintype.prod_sum (fun (r : Fin d) (bit : Bool) => if bit then x r else 1 - x r)]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- `booleCubePoly B x + booleCubeComplementPoly B x = 1`. -/
theorem booleCubePoly_add_complement {d : ℕ} (B : (Fin d → Bool) → Bool) (x : Fin d → ℚ) :
    booleCubePoly B x + booleCubeComplementPoly B x = 1 := by
  unfold booleCubePoly booleCubeComplementPoly
  rw [← Finset.sum_add_distrib]
  have hterm :
      (∑ b : Fin d → Bool,
        ((if B b then mintermWeight b x else 0) + (if B b then 0 else mintermWeight b x))) =
      ∑ b : Fin d → Bool, mintermWeight b x := by
    refine Finset.sum_congr rfl fun b _ => ?_
    cases B b <;> simp
  rw [hterm]
  exact minterm_partition_of_unity d x

/-- **Theorem 3a (`mass_action_minterm_eq_boolecube`)**: On the complementary invariant
simplex `x_i + x̄_i = 1`, the activation-minus-deactivation mass-action rate equals the
canonical BooleCube vector field identically over `ℚ`. -/
theorem mass_action_minterm_eq_boolecube {n : ℕ}
    (B : Fin n → (Fin n → Bool) → Bool) (tau : Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) :
    mintermMassActionRhs B tau x i = booleCubeRhs B tau x i := by
  unfold mintermMassActionRhs booleCubeRhs
  have hcomp : booleCubeComplementPoly (B i) x = 1 - booleCubePoly (B i) x := by
    have h := booleCubePoly_add_complement (B i) x
    linarith
  rw [hcomp]
  ring

/-- Helper: Baez–Pollard monomial of a complementary-place minterm transition equals
`(compMarking x (i, !active)) * mintermWeight row x` (including when `row i = !active`,
where input multiplicity is `2`). -/
theorem minterm_monomial_eq {n : ℕ} (i : Fin n) (row : Fin n → Bool) (active : Bool)
    (x : Fin n → ℚ) :
    ∏ p : Fin n × Bool, (compMarking x p) ^ (mintermInputMult i row active p) =
      compMarking x (i, !active) * mintermWeight row x := by
  have hsplit :
      (∏ p : Fin n × Bool, (compMarking x p) ^ (mintermInputMult i row active p)) =
      (∏ p : Fin n × Bool, (compMarking x p) ^ (if p = (i, !active) then 1 else 0)) *
      (∏ p : Fin n × Bool, (compMarking x p) ^ (if row p.1 = p.2 then 1 else 0)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    unfold mintermInputMult
    rw [pow_add]
  rw [hsplit]
  have hleft :
      (∏ p : Fin n × Bool, (compMarking x p) ^ (if p = (i, !active) then 1 else 0)) =
        compMarking x (i, !active) := by
    rw [Finset.prod_eq_single (i, !active)]
    · simp
    · intro p _ hp
      simp [hp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hright :
      (∏ p : Fin n × Bool, (compMarking x p) ^ (if row p.1 = p.2 then 1 else 0)) =
        mintermWeight row x := by
    rw [Fintype.prod_prod_type]
    unfold mintermWeight
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fintype.prod_bool]
    cases hr : row r <;> simp [compMarking]
  rw [hleft, hright]

/-- **Theorem 3b (`petri_mass_action_eq_boolecube`)**: The full Baez–Pollard mass-action
vector field computed directly from the Petri net's input/output arc multiplicities
(`mintermInputMult`, `mintermStoich`) equals `booleCubeRhs` identically for every Boolean
network `B`, relaxation vector `tau`, rational state `x`, and variable `i`. -/
theorem petri_mass_action_eq_boolecube {n : ℕ}
    (B : Fin n → (Fin n → Bool) → Bool) (tau : Fin n → ℚ) (x : Fin n → ℚ) (i : Fin n) :
    petriMintermRhs B tau x i = booleCubeRhs B tau x i := by
  rw [← mass_action_minterm_eq_boolecube]
  unfold petriMintermRhs
  rw [Finset.sum_eq_single i]
  · have hrow :
        (∑ row : Fin n → Bool,
          (1 / tau i) * mintermStoich i row (B i row) (i, true) *
            ∏ p : Fin n × Bool, (compMarking x p) ^ (mintermInputMult i row (B i row) p)) =
        ∑ row : Fin n → Bool,
          ((if B i row then (1 - x i) * mintermWeight row x else 0) -
           (if B i row then 0 else x i * mintermWeight row x)) / tau i := by
      refine Finset.sum_congr rfl fun row _ => ?_
      rw [minterm_monomial_eq i row (B i row) x]
      have hst := (mintermStoich_values i row (B i row)).2.1
      rw [hst]
      cases hB : B i row <;> simp [compMarking] <;> ring
    rw [hrow, ← Finset.sum_div, Finset.sum_sub_distrib]
    have hpos :
        (∑ row : Fin n → Bool, if B i row then (1 - x i) * mintermWeight row x else 0) =
          (1 - x i) * booleCubePoly (B i) x := by
      unfold booleCubePoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun row _ => ?_
      cases B i row <;> simp
    have hneg :
        (∑ row : Fin n → Bool, if B i row then 0 else x i * mintermWeight row x) =
          x i * booleCubeComplementPoly (B i) x := by
      unfold booleCubeComplementPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun row _ => ?_
      cases B i row <;> simp
    rw [hpos, hneg]
    rfl
  · intro j _ hji
    refine Finset.sum_eq_zero fun row _ => ?_
    have hz := (mintermStoich_values j row (B j row)).2.2 i true (Ne.symm hji)
    rw [hz]
    ring
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-! ### 3. Boolean vertex fixed-point correspondence -/

/-- At a Boolean vertex `b`, `mintermWeight b' (vertexRat b)` is the Kronecker delta `δ_{b', b}`. -/
theorem mintermWeight_vertex {d : ℕ} (b b' : Fin d → Bool) :
    mintermWeight b' (vertexRat b) = if b' = b then 1 else 0 := by
  by_cases h : b' = b
  · subst h
    simp only [↓reduceIte]
    unfold mintermWeight vertexRat boolToRat
    refine Finset.prod_eq_one fun r _ => ?_
    cases b' r <;> norm_num
  · simp only [h, ↓reduceIte]
    have hex : ∃ r : Fin d, b' r ≠ b r := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨r, hr⟩
    unfold mintermWeight
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    unfold vertexRat boolToRat
    cases hb' : b' r <;> cases hb : b r <;> simp_all

/-- At every Boolean vertex `b`, `booleCubePoly B (vertexRat b) = boolToRat (B b)`. -/
theorem booleCubePoly_vertex {d : ℕ} (B : (Fin d → Bool) → Bool) (b : Fin d → Bool) :
    booleCubePoly B (vertexRat b) = boolToRat (B b) := by
  unfold booleCubePoly
  rw [Finset.sum_eq_single b]
  · rw [mintermWeight_vertex b b]
    simp [boolToRat]
  · intro b' _ hb'
    rw [mintermWeight_vertex b b']
    simp [hb']
  · intro hmem; exact absurd (Finset.mem_univ b) hmem

/-- **Theorem 4 (`boolecube_vertex_fixed_point_iff`)**: At every Boolean corner `b ∈ {0, 1}^n`
and positive relaxation times `τ_i > 0`, `B_i(b) = b_i` if and only if
`booleCubeRhs B tau (vertexRat b) i = 0`. -/
theorem boolecube_vertex_fixed_point_iff {n : ℕ}
    (B : Fin n → (Fin n → Bool) → Bool) (tau : Fin n → ℚ)
    (htau : ∀ i : Fin n, 0 < tau i) (b : Fin n → Bool) (i : Fin n) :
    B i b = b i ↔ booleCubeRhs B tau (vertexRat b) i = 0 := by
  unfold booleCubeRhs
  rw [booleCubePoly_vertex (B i) b]
  have hne : tau i ≠ 0 := ne_of_gt (htau i)
  rw [div_eq_zero_iff]
  simp only [hne, or_false]
  unfold vertexRat boolToRat
  cases B i b <;> cases b i <;> norm_num

/-! ### 4. Trap-space face invariance (Schwieger et al. 2018) -/

/-- Boolean state `b` lies in the subspace `sub : Fin d → Option Bool`. -/
def InSubspaceBool {d : ℕ} (sub : Fin d → Option Bool) (b : Fin d → Bool) : Prop :=
  ∀ (r : Fin d) (v : Bool), sub r = some v → b r = v

/-- Continuous rational state `x` lies in the continuous face of subspace `sub`. -/
def InSubspaceRat {d : ℕ} (sub : Fin d → Option Bool) (x : Fin d → ℚ) : Prop :=
  ∀ (r : Fin d) (v : Bool), sub r = some v → x r = boolToRat v

/-- Any minterm outside subspace `sub` vanishes identically on the continuous face of `sub`. -/
theorem mintermWeight_eq_zero_of_not_in_subspace {d : ℕ}
    (sub : Fin d → Option Bool) (b : Fin d → Bool) (x : Fin d → ℚ)
    (hx : InSubspaceRat sub x) (hb : ¬ InSubspaceBool sub b) :
    mintermWeight b x = 0 := by
  unfold InSubspaceBool at hb
  push Not at hb
  rcases hb with ⟨r, v, hsub, hne⟩
  unfold mintermWeight
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  have hxr : x r = boolToRat v := hx r v hsub
  rw [hxr]
  unfold boolToRat
  cases hbr : b r <;> cases v <;> simp_all

/-- **Theorem 5 (`trap_space_face_invariant`)**: If `B` evaluates to constant `c : Bool` on
every Boolean completion of subspace `sub`, then `booleCubePoly B x = boolToRat c` across
the ENTIRE continuous trap-space face `InSubspaceRat sub x` (Schwieger et al. 2018). -/
theorem trap_space_face_invariant {d : ℕ}
    (B : (Fin d → Bool) → Bool) (sub : Fin d → Option Bool) (c : Bool)
    (htrap : ∀ b : Fin d → Bool, InSubspaceBool sub b → B b = c)
    (x : Fin d → ℚ) (hx : InSubspaceRat sub x) :
    booleCubePoly B x = boolToRat c := by
  cases c
  · -- c = false: every true minterm lies outside sub, hence vanishes on the face
    unfold booleCubePoly boolToRat
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hB : B b = true
    · have hnot : ¬ InSubspaceBool sub b := fun hmem => by
        have := htrap b hmem
        simp [hB] at this
      simp [hB, mintermWeight_eq_zero_of_not_in_subspace sub b x hx hnot]
    · simp [hB]
  · -- c = true: every false minterm lies outside sub, so complement poly = 0
    have hcomp_zero : booleCubeComplementPoly B x = 0 := by
      unfold booleCubeComplementPoly
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hB : B b = true
      · simp [hB]
      · have hnot : ¬ InSubspaceBool sub b := fun hmem => by
          have := htrap b hmem
          exact hB this
        simp [hB, mintermWeight_eq_zero_of_not_in_subspace sub b x hx hnot]
    have hsum := booleCubePoly_add_complement B x
    unfold boolToRat
    simp only [↓reduceIte]
    linarith

/-! ### 5. Exact multilinear partial derivatives & sign-functor compatibility -/

/-- Exact algebraic multilinear partial derivative `∂P_B / ∂x_j = P_B(x[j↦1]) - P_B(x[j↦0])`. -/
def booleCubePartial {d : ℕ} (B : (Fin d → Bool) → Bool) (j : Fin d) (x : Fin d → ℚ) : ℚ :=
  booleCubePoly B (Function.update x j 1) - booleCubePoly B (Function.update x j 0)

/-- Exact affine-linear expansion of `booleCubePoly` in coordinate `j`:
`P_B(x) = P_B(x[j↦0]) + x_j · (∂P_B / ∂x_j)(x)`. -/
theorem booleCubePoly_affine_in_coord {d : ℕ}
    (B : (Fin d → Bool) → Bool) (j : Fin d) (x : Fin d → ℚ) :
    booleCubePoly B x =
      booleCubePoly B (Function.update x j 0) + x j * booleCubePartial B j x := by
  have hmin : ∀ b : Fin d → Bool,
      mintermWeight b x =
        mintermWeight b (Function.update x j 0) +
          x j * (mintermWeight b (Function.update x j 1) -
            mintermWeight b (Function.update x j 0)) := by
    intro b
    unfold mintermWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hrest1 :
        (∏ r ∈ Finset.univ.erase j,
          if b r then Function.update x j 1 r else 1 - Function.update x j 1 r) =
        ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      simp [Function.update_of_ne hrj]
    have hrest0 :
        (∏ r ∈ Finset.univ.erase j,
          if b r then Function.update x j 0 r else 1 - Function.update x j 0 r) =
        ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      simp [Function.update_of_ne hrj]
    rw [hrest1, hrest0]
    simp only [Function.update_self]
    cases b j
    · simp; ring
    · simp
  unfold booleCubePartial booleCubePoly
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases B b
  · simp
  · simp only [↓reduceIte]
    exact hmin b

/-- Helper: express `booleCubePartial B j x` as a weighted sum of finite differences
`B(b[j↦true]) - B(b[j↦false])` over all contexts `b` with `b j = false`. -/
theorem booleCubePartial_eq_context_sum {d : ℕ}
    (B : (Fin d → Bool) → Bool) (j : Fin d) (x : Fin d → ℚ) :
    booleCubePartial B j x =
      ∑ b ∈ Finset.univ.filter (fun b : Fin d → Bool => b j = false),
        (boolToRat (B (Function.update b j true)) - boolToRat (B (Function.update b j false))) *
          ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
  have h1 :
      booleCubePoly B (Function.update x j 1) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin d → Bool => b j = false),
          boolToRat (B (Function.update b j true)) *
            ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
    unfold booleCubePoly
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin d → Bool => b j = true)]
    have hfalse_zero :
        (∑ b ∈ Finset.univ.filter (fun b : Fin d → Bool => ¬ b j = true),
          if B b then mintermWeight b (Function.update x j 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbj : b j = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hb).2
      have hw : mintermWeight b (Function.update x j 1) = 0 := by
        unfold mintermWeight
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hbj]
      simp [hw]
    rw [hfalse_zero, add_zero]
    refine Finset.sum_bij (fun b _ => Function.update b j false) ?_ ?_ ?_ ?_
    · intro b _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1t : b₁ j = true := (Finset.mem_filter.mp hb₁).2
      have h2t : b₂ j = true := (Finset.mem_filter.mp hb₂).2
      funext r
      by_cases hrj : r = j
      · subst hrj; rw [h1t, h2t]
      · have := congrFun heq r
        simpa [Function.update_of_ne hrj] using this
    · intro b hb
      have hbf : b j = false := (Finset.mem_filter.mp hb).2
      refine ⟨Function.update b j true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      funext r
      by_cases hrj : r = j
      · subst hrj; simp [hbf]
      · simp [Function.update_of_ne hrj]
    · intro b hb
      have hbt : b j = true := (Finset.mem_filter.mp hb).2
      have hupd : Function.update (Function.update b j false) j true = b := by
        funext r
        by_cases hrj : r = j
        · subst hrj; simp [hbt]
        · simp [Function.update_of_ne hrj]
      rw [hupd]
      unfold mintermWeight
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [hbt, ↓reduceIte, Function.update_self, one_mul]
      have hrest :
          (∏ r ∈ Finset.univ.erase j,
            if b r then Function.update x j 1 r else 1 - Function.update x j 1 r) =
          ∏ r ∈ Finset.univ.erase j,
            if Function.update b j false r then x r else 1 - x r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        simp [Function.update_of_ne hrj]
      rw [hrest]
      unfold boolToRat
      cases B b <;> simp
  have h0 :
      booleCubePoly B (Function.update x j 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin d → Bool => b j = false),
          boolToRat (B (Function.update b j false)) *
            ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
    unfold booleCubePoly
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin d → Bool => b j = false)]
    have htrue_zero :
        (∑ b ∈ Finset.univ.filter (fun b : Fin d → Bool => ¬ b j = false),
          if B b then mintermWeight b (Function.update x j 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbj : b j = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hb).2
      have hw : mintermWeight b (Function.update x j 0) = 0 := by
        unfold mintermWeight
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        simp [hbj]
      simp [hw]
    rw [htrue_zero, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbf : b j = false := (Finset.mem_filter.mp hb).2
    have hupd : Function.update b j false = b := by
      funext r
      by_cases hrj : r = j
      · subst hrj; simp [hbf]
      · simp [Function.update_of_ne hrj]
    rw [hupd]
    unfold mintermWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Function.update_self, sub_zero, one_mul]
    have hrest :
        (∏ r ∈ Finset.univ.erase j,
          if b r then Function.update x j 0 r else 1 - Function.update x j 0 r) =
        ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      simp [Function.update_of_ne hrj]
    rw [hrest]
    unfold boolToRat
    cases B b <;> simp
  unfold booleCubePartial
  rw [h1, h0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- **Theorem 6 (`not_cycle_smooth_fixed_point`)**: Constructive counterexample to blanket
cycle preservation — the 1-variable `NOT` rule `B(b) = !b` has NO Boolean fixed point, yet
its canonical BooleCube `1 - 2x` has a unique equilibrium at `x* = 1/2` with strictly
negative derivative `-2 < 0`. -/
def notRule : Fin 1 → (Fin 1 → Bool) → Bool := fun _ b => !(b 0)

theorem not_cycle_smooth_fixed_point :
    (∀ b : Fin 1 → Bool, ¬ (∀ i : Fin 1, notRule i b = b i)) ∧
    (∀ x : Fin 1 → ℚ, booleCubeRhs notRule (fun _ => 1) x 0 = 1 - 2 * x 0) ∧
    (∀ x : Fin 1 → ℚ, booleCubeRhs notRule (fun _ => 1) x 0 = 0 ↔ x 0 = 1 / 2) ∧
    (booleCubePartial (notRule 0) 0 (fun _ => 1 / 2) - 1 = -2 ∧ (-2 : ℚ) < 0) := by
  have hpoly : ∀ x : Fin 1 → ℚ, booleCubePoly (notRule 0) x = 1 - x 0 := by
    intro x
    unfold booleCubePoly mintermWeight notRule
    let b0 : Fin 1 → Bool := fun _ => false
    let b1 : Fin 1 → Bool := fun _ => true
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hb : b 0
      · left; funext i; fin_cases i; exact hb
      · right; funext i; fin_cases i; exact hb
    have hne : b0 ≠ b1 := fun h => by
      have := congrFun h 0
      simp [b0, b1] at this
    rw [huniv, Finset.sum_pair hne]
    simp [b0, b1]
  have hrhs : ∀ x : Fin 1 → ℚ, booleCubeRhs notRule (fun _ => 1) x 0 = 1 - 2 * x 0 := by
    intro x
    unfold booleCubeRhs
    rw [hpoly x]
    ring
  refine ⟨?_, hrhs, ?_, ?_⟩
  · intro b hfp
    have h0 := hfp 0
    unfold notRule at h0
    cases hb : b 0 <;> simp [hb] at h0
  · intro x
    rw [hrhs x]
    constructor <;> intro h <;> linarith
  · constructor
    · unfold booleCubePartial
      rw [hpoly (Function.update (fun _ : Fin 1 => (1 / 2 : ℚ)) 0 1)]
      rw [hpoly (Function.update (fun _ : Fin 1 => (1 / 2 : ℚ)) 0 0)]
      simp only [Function.update_self]
      norm_num
    · norm_num

/-- **Theorem 7a (`unate_positive_partial_nonneg`)**: If `B` is monotonically nondecreasing
in input `j`, then its multilinear partial derivative `∂P_B / ∂x_j` is nonnegative everywhere
on the unit hypercube `[0, 1]^d` (exact positive sign-functor compatibility). -/
theorem unate_positive_partial_nonneg {d : ℕ}
    (B : (Fin d → Bool) → Bool) (j : Fin d)
    (hmono : ∀ b : Fin d → Bool,
      B (Function.update b j false) = true → B (Function.update b j true) = true)
    (x : Fin d → ℚ) (hx : ∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1) :
    0 ≤ booleCubePartial B j x := by
  rw [booleCubePartial_eq_context_sum]
  refine Finset.sum_nonneg fun b _ => ?_
  have hdiff :
      0 ≤ boolToRat (B (Function.update b j true)) - boolToRat (B (Function.update b j false)) := by
    unfold boolToRat
    cases h0 : B (Function.update b j false)
    · cases B (Function.update b j true) <;> norm_num
    · have h1 := hmono b h0
      rw [h1]
      norm_num
  have hprod : 0 ≤ ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
    refine Finset.prod_nonneg fun r _ => ?_
    rcases hx r with ⟨hlo, hhi⟩
    cases b r <;> simp <;> linarith
  exact mul_nonneg hdiff hprod

/-- **Theorem 7b (`unate_negative_partial_nonpos`)**: If `B` is monotonically nonincreasing
in input `j`, then its multilinear partial derivative `∂P_B / ∂x_j` is nonpositive everywhere
on the unit hypercube `[0, 1]^d` (exact negative sign-functor compatibility). -/
theorem unate_negative_partial_nonpos {d : ℕ}
    (B : (Fin d → Bool) → Bool) (j : Fin d)
    (hanti : ∀ b : Fin d → Bool,
      B (Function.update b j true) = true → B (Function.update b j false) = true)
    (x : Fin d → ℚ) (hx : ∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1) :
    booleCubePartial B j x ≤ 0 := by
  rw [booleCubePartial_eq_context_sum]
  refine Finset.sum_nonpos fun b _ => ?_
  have hdiff :
      boolToRat (B (Function.update b j true)) - boolToRat (B (Function.update b j false)) ≤ 0 := by
    unfold boolToRat
    cases h1 : B (Function.update b j true)
    · cases B (Function.update b j false) <;> norm_num
    · have h0 := hanti b h1
      rw [h0]
      norm_num
  have hprod : 0 ≤ ∏ r ∈ Finset.univ.erase j, if b r then x r else 1 - x r := by
    refine Finset.prod_nonneg fun r _ => ?_
    rcases hx r with ⟨hlo, hhi⟩
    cases b r <;> simp <;> linarith
  exact mul_nonpos_of_nonpos_of_nonneg hdiff hprod

end BooleanPetri

end CategoricalEcologyProofs
