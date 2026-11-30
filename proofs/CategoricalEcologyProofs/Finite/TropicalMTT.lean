import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
# CategoricalEcologyProofs.Finite.TropicalMTT

Formal verification of anisotropic tropical `(min, +)` Minimum Travel Time (MTT) wildfire
arrival relaxation (`LandscapeDisturbance.simulate_fire_arrival`, `CategoricalEcology.OpenFireCospan`,
`CategoricalEcology.LawvereCategory`) over any ordered field `K` (`ℚ` or `ℝ`).

## Results

* `mttRelax_le_init` and `mttRelax_le_step`: relaxation upper bounds.
* `mttRelax_mono`: single-step monotonicity in edge travel times, initial boundary arrivals,
  and current estimates.
* `mttIter_mono_cost`: **Fuel-break / prescribed-burn monotonicity** — raising directed
  cell-to-cell travel times `C₁ ≤ C₂` never decreases arrival times at any cell or iteration.
* `mttIter_mono_init`: **Ignition antitonicity** — lowering initial ignition times never
  delays arrival anywhere.
* `mttIter_antitone_steps`: monotone non-increasing Bellman–Ford convergence.
* `mttFixedPoint_triangle`: every Bellman–Ford MTT fixed point obeys the asymmetric Lawvere
  triangle inequality `T u ≤ T v + C v u`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CategoricalEcologyProofs

open Finset

section TropicalMTT

variable {V K : Type} [Fintype V] [Nonempty V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One tropical `(min, +)` Bellman–Ford arrival-time relaxation step from directed travel-time
matrix `C : V → V → K` and initial arrival profile `init : V → K`. -/
def mttRelax (C : V → V → K) (init : V → K) (T : V → K) (u : V) : K :=
  min (init u) (Finset.univ.inf' Finset.univ_nonempty fun v => T v + C v u)

/-- `k` iterations of tropical MTT relaxation starting from `init`. -/
def mttIter (C : V → V → K) (init : V → K) : ℕ → (V → K)
  | 0 => init
  | k + 1 => mttRelax C init (mttIter C init k)

theorem mttRelax_le_init (C : V → V → K) (init T : V → K) (u : V) :
    mttRelax C init T u ≤ init u :=
  min_le_left _ _

theorem mttRelax_le_step (C : V → V → K) (init T : V → K) (v u : V) :
    mttRelax C init T u ≤ T v + C v u :=
  le_trans (min_le_right _ _) (Finset.inf'_le (f := fun w => T w + C w u) (Finset.mem_univ v))

/-- Joint monotonicity of one tropical MTT relaxation step. -/
theorem mttRelax_mono {C₁ C₂ : V → V → K} {init₁ init₂ T₁ T₂ : V → K}
    (hC : ∀ v u, C₁ v u ≤ C₂ v u)
    (hInit : ∀ u, init₁ u ≤ init₂ u)
    (hT : ∀ u, T₁ u ≤ T₂ u) (u : V) :
    mttRelax C₁ init₁ T₁ u ≤ mttRelax C₂ init₂ T₂ u := by
  unfold mttRelax
  refine min_le_min (hInit u) ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun v _ => ?_
  exact le_trans (Finset.inf'_le (f := fun w => T₁ w + C₁ w u) (Finset.mem_univ v))
    (add_le_add (hT v) (hC v u))

/-- Fuel-break / prescribed-burn monotonicity: increasing edge travel times `C₁ ≤ C₂`
monotonically delays (never accelerates) fire arrival at every cell and every step `k`. -/
theorem mttIter_mono_cost {C₁ C₂ : V → V → K} (hC : ∀ v u, C₁ v u ≤ C₂ v u)
    (init : V → K) : ∀ k u, mttIter C₁ init k u ≤ mttIter C₂ init k u
  | 0, _ => le_refl _
  | k + 1, u => mttRelax_mono hC (fun _ => le_refl _) (mttIter_mono_cost hC init k) u

/-- Ignition-set antitonicity: reducing initial ignition times `init₁ ≤ init₂` never delays
fire arrival anywhere. -/
theorem mttIter_mono_init (C : V → V → K) {init₁ init₂ : V → K}
    (hInit : ∀ u, init₁ u ≤ init₂ u) : ∀ k u, mttIter C init₁ k u ≤ mttIter C init₂ k u
  | 0, u => hInit u
  | k + 1, u => mttRelax_mono (fun _ _ => le_refl _) hInit (mttIter_mono_init C hInit k) u

/-- Monotone non-increasing Bellman–Ford relaxation sequence. -/
theorem mttIter_antitone_steps (C : V → V → K) (init : V → K) :
    ∀ k u, mttIter C init (k + 1) u ≤ mttIter C init k u
  | 0, u => mttRelax_le_init C init init u
  | k + 1, u =>
      mttRelax_mono (fun _ _ => le_refl _) (fun _ => le_refl _) (mttIter_antitone_steps C init k) u

/-- Every fixed point of tropical MTT relaxation obeys the asymmetric Lawvere triangle
inequality `T u ≤ T v + C v u`. -/
theorem mttFixedPoint_triangle {C : V → V → K} {init T : V → K}
    (hfp : ∀ u, T u = mttRelax C init T u) (v u : V) :
    T u ≤ T v + C v u := by
  rw [hfp u]
  exact mttRelax_le_step C init T v u

/-- Any fixed point `T` of `mttRelax C init` lies below every finite iterate `mttIter C init k`. -/
theorem mttFixedPoint_le_mttIter {C : V → V → K} {init T : V → K}
    (hfp : ∀ u, T u = mttRelax C init T u) : ∀ k u, T u ≤ mttIter C init k u
  | 0, u => by
      rw [hfp u]
      exact mttRelax_le_init C init T u
  | k + 1, u => by
      rw [hfp u]
      exact mttRelax_mono (fun _ _ => le_refl _) (fun _ => le_refl _)
        (mttFixedPoint_le_mttIter hfp k) u

end TropicalMTT

end CategoricalEcologyProofs
