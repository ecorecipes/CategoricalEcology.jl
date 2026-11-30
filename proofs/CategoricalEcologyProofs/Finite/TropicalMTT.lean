import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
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

/-- Ignition-anchored Bellman–Ford fixed point on a directed travel-time graph:
ignition cells arrive at `0`, and every non-ignition cell attains the exact minimum
arrival time `T v + C v u` over distinct predecessors `v ≠ u`. -/
def IsBellmanFixedPoint (ign : V → Prop) (C : V → V → K) (T : V → K) : Prop :=
  ∀ u : V,
    (ign u → T u = 0) ∧
    (¬ ign u →
      (∀ v : V, v ≠ u → T u ≤ T v + C v u) ∧
      (∃ v : V, v ≠ u ∧ T u = T v + C v u))

/-- Strictly positive off-diagonal travel times eliminate zero-cost self-supporting cycles,
forcing every ignition-anchored Bellman fixed point to be nonnegative everywhere. -/
theorem mttBellmanFP_nonneg_of_pos_offdiag {ign : V → Prop} {C : V → V → K} {T : V → K}
    (hpos : ∀ v u : V, v ≠ u → 0 < C v u)
    (hfp : IsBellmanFixedPoint ign C T) : ∀ u : V, 0 ≤ T u := by
  intro w
  obtain ⟨u, _, hmin⟩ := Finset.exists_min_image Finset.univ T Finset.univ_nonempty
  have hu_nonneg : 0 ≤ T u := by
    by_contra hneg
    push Not at hneg
    have hnot : ¬ ign u := by
      intro hign
      have hz := (hfp u).1 hign
      exact lt_irrefl (0 : K) (hz ▸ hneg)
    obtain ⟨v, hvu, heq⟩ := ((hfp u).2 hnot).2
    have hcvu : 0 < C v u := hpos v u hvu
    have hle : T u ≤ T v := hmin v (Finset.mem_univ v)
    have hlt : T v < T v + C v u := lt_add_of_pos_right (T v) hcvu
    rw [← heq] at hlt
    exact not_lt_of_ge hle hlt
  exact le_trans hu_nonneg (hmin w (Finset.mem_univ w))

/-- **Fuel-break Bellman Fixed-Point Monotonicity**: if directed travel times increase
(`C₁ ≤ C₂`) and `C₂` has strictly positive off-diagonal travel times, then every
ignition-anchored Bellman fixed point `T₁` of `C₁` is pointwise `≤` every ignition-anchored
Bellman fixed point `T₂` of `C₂`. -/
theorem mttBellmanFP_mono_of_pos_offdiag [DecidableEq V]
    {ign : V → Prop} {C₁ C₂ : V → V → K} {T₁ T₂ : V → K}
    (hC : ∀ v u : V, v ≠ u → C₁ v u ≤ C₂ v u)
    (hpos₂ : ∀ v u : V, v ≠ u → 0 < C₂ v u)
    (hfp₁ : IsBellmanFixedPoint ign C₁ T₁)
    (hfp₂ : IsBellmanFixedPoint ign C₂ T₂) :
    ∀ u : V, T₁ u ≤ T₂ u := by
  classical
  by_contra hall
  push Not at hall
  let S : Finset V := Finset.univ.filter fun w => T₂ w < T₁ w
  have hSne : S.Nonempty := by
    obtain ⟨w, hw⟩ := hall
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S T₂ hSne
  have hu_lt : T₂ u < T₁ u := (Finset.mem_filter.mp huS).2
  have hnot_ign : ¬ ign u := by
    intro hign
    have h1 := (hfp₁ u).1 hign
    have h2 := (hfp₂ u).1 hign
    rw [h1, h2] at hu_lt
    exact lt_irrefl (0 : K) hu_lt
  obtain ⟨v, hvu, heq₂⟩ := ((hfp₂ u).2 hnot_ign).2
  have hTv_lt : T₂ v < T₂ u := by
    have hcvu : 0 < C₂ v u := hpos₂ v u hvu
    have hlt : T₂ v < T₂ v + C₂ v u := lt_add_of_pos_right (T₂ v) hcvu
    rwa [← heq₂] at hlt
  have hv_notS : v ∉ S := by
    intro hvS
    exact not_lt_of_ge (hmin v hvS) hTv_lt
  have hT12v : T₁ v ≤ T₂ v := by
    by_contra hgt
    push Not at hgt
    exact hv_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hgt⟩)
  have htri₁ : T₁ u ≤ T₁ v + C₁ v u := ((hfp₁ u).2 hnot_ign).1 v hvu
  have hle : T₁ u ≤ T₂ u := by
    calc
      T₁ u ≤ T₁ v + C₁ v u := htri₁
      _ ≤ T₂ v + C₂ v u := add_le_add hT12v (hC v u hvu)
      _ = T₂ u := heq₂.symm
  exact not_lt_of_ge hle hu_lt

/-- **Bellman Fixed-Point Uniqueness**: strictly positive off-diagonal travel times guarantee
a unique ignition-anchored Bellman fixed point (closing zero-cycle loopholes). -/
theorem mttBellmanFP_unique_of_pos_offdiag [DecidableEq V]
    {ign : V → Prop} {C : V → V → K} {T₁ T₂ : V → K}
    (hpos : ∀ v u : V, v ≠ u → 0 < C v u)
    (hfp₁ : IsBellmanFixedPoint ign C T₁)
    (hfp₂ : IsBellmanFixedPoint ign C T₂) :
    ∀ u : V, T₁ u = T₂ u := fun u =>
  le_antisymm
    (mttBellmanFP_mono_of_pos_offdiag (fun _ _ _ => le_refl _) hpos hfp₁ hfp₂ u)
    (mttBellmanFP_mono_of_pos_offdiag (fun _ _ _ => le_refl _) hpos hfp₂ hfp₁ u)

/-- **Full Asymmetric Lawvere Triangle Inequality**: for any ignition-anchored Bellman fixed
point with nonnegative diagonal and strictly positive off-diagonal travel times,
`T u ≤ T v + C v u` holds for ALL pairs `(v, u)` (including ignition cells and `v = u`). -/
theorem mttBellmanFP_triangle_all {ign : V → Prop} {C : V → V → K} {T : V → K}
    (hdiag : ∀ u : V, 0 ≤ C u u)
    (hpos : ∀ v u : V, v ≠ u → 0 < C v u)
    (hfp : IsBellmanFixedPoint ign C T) (v u : V) :
    T u ≤ T v + C v u := by
  have hnn := mttBellmanFP_nonneg_of_pos_offdiag hpos hfp
  by_cases hign : ign u
  · rw [(hfp u).1 hign]
    have hCnn : 0 ≤ C v u := by
      by_cases hvu : v = u
      · subst hvu; exact hdiag v
      · exact le_of_lt (hpos v u hvu)
    exact add_nonneg (hnn v) hCnn
  · by_cases hvu : v = u
    · subst hvu
      exact le_add_of_nonneg_right (hdiag v)
    · exact ((hfp u).2 hign).1 v hvu

end TropicalMTT

end CategoricalEcologyProofs
