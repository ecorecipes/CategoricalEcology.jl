import CategoricalEcologyProofs.Certificate.Wave5Checkers

/-!
# SA-Pass shadow module: Wave 8 Conception Presheaves, Conceptual Slippage & `"conception-slippage/1"`

Claim `ce.wave8-contested-concepts`, from `CategoricalEcologyProofs.Finite.Wave8ContestedConcepts`
and `RawConceptionSlippage.accepts_sound`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.Wave8ContestedConcepts

open Finset CategoricalEcologyProofs CategoricalEcologyProofs.Certificate

abbrev Candidate : Prop :=
  -- Shadow 1: Slippage nonnegativity, diagonal vanishing, subset characterisation & global-section equivalence
  ((∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
      0 ≤ pairSlippage U hm c₁ c₂) ∧
   (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k),
      pairSlippage U hm c c = 0) ∧
   (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
      pairSlippage U hm c₁ c₂ = 0 ↔ argmaxSet U hm c₁ ⊆ argmaxSet U hm c₂) ∧
   (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (aStar : Fin m),
      IsGlobalSection U hm aStar ↔ ∀ c : Fin k, actionSlippage U hm c aStar = 0) ∧
   (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
      (∀ a b : Fin m, U c₁ a ≤ U c₁ b → U c₂ a ≤ U c₂ b) →
      pairSlippage U hm c₁ c₂ = 0)) ∧
  -- Shadow 2: Range bound, monotone-refinement triangle inequality & universal Lawvere sup-metric bound
  ((∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
      pairSlippage U hm c₁ c₂ ≤ conceptionRange U hm c₂) ∧
   (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ c₃ : Fin k),
      (∀ a b : Fin m, U c₂ a ≤ U c₂ b → U c₃ b - U c₃ a ≤ U c₂ b - U c₂ a) →
      pairSlippage U hm c₁ c₃ ≤ pairSlippage U hm c₁ c₂ + pairSlippage U hm c₂ c₃) ∧
   (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ c₃ : Fin k),
      pairSlippage U hm c₁ c₃ ≤
        2 * conceptionSupDist U hm c₁ c₂ + 2 * conceptionSupDist U hm c₂ c₃)) ∧
  -- Shadow 3: Convex stability of global sections & constructive conservation trolley counterexample
  ((∀ {k m : ℕ} {U : Fin k → Fin m → ℚ} {hm : 0 < m} {aStar : Fin m} {w : Fin k → ℚ},
      IsGlobalSection U hm aStar →
      (∀ c : Fin k, 0 ≤ w c) →
      (∑ c : Fin k, w c = 1) →
      (∀ a : Fin m, convexConceptionScore U w a ≤ convexConceptionScore U w aStar) ∧
      (∀ lo : ℚ, (∀ c : Fin k, lo ≤ U c aStar) → lo ≤ convexConceptionScore U w aStar)) ∧
   ((¬ ∃ a : Fin 2, IsGlobalSection trolleyPayoffs (by decide) a) ∧
    0 < pairSlippage trolleyPayoffs (by decide) 0 1 ∧
    0 < pairSlippage trolleyPayoffs (by decide) 1 0 ∧
    pairSlippage trolleyPayoffs (by decide) 0 1 = 6 ∧
    pairSlippage trolleyPayoffs (by decide) 1 0 = 6)) ∧
  -- Shadow 4: Soundness of `"conception-slippage/1"` certificate checker
  (∀ r : RawConceptionSlippage, checkConceptionSlippage r = true →
    0 < r.nConceptions ∧
    ∃ ha : 0 < r.nActions,
      0 ≤ r.exactMaxSlippage ∧
      r.exactMaxSlippage ≤ r.claimedMaxSlippage ∧
      (∀ e : ℕ × ℕ, e ∈ r.restrictions →
        ∃ (hs : e.1 < r.nConceptions) (hd : e.2 < r.nConceptions),
          0 ≤ pairSlippage r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩ ∧
          pairSlippage r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩ ≤ r.exactMaxSlippage ∧
          pairSlippage r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩ ≤ conceptionRange r.U ha ⟨e.2, hd⟩) ∧
      (r.exactMaxSlippage = 0 →
        ∀ e : ℕ × ℕ, e ∈ r.restrictions →
          ∀ (hs : e.1 < r.nConceptions) (hd : e.2 < r.nConceptions),
            argmaxSet r.U ha ⟨e.1, hs⟩ ⊆ argmaxSet r.U ha ⟨e.2, hd⟩) ∧
      (∀ idx : ℕ, r.globalSection = some idx →
        ∃ hlt : idx < r.nActions,
          IsGlobalSection r.U ha ⟨idx, hlt⟩ ∧
          (∀ c : Fin r.nConceptions, actionSlippage r.U ha c ⟨idx, hlt⟩ = 0) ∧
          (∀ w : Fin r.nConceptions → ℚ, (∀ c, 0 ≤ w c) → (∑ c, w c = 1) →
            ∀ a : Fin r.nActions,
              convexConceptionScore r.U w a ≤ convexConceptionScore r.U w ⟨idx, hlt⟩)) ∧
      (r.globalSection = none → ∀ a : Fin r.nActions, ¬ IsGlobalSection r.U ha a))

/-- Slippage nonnegativity, diagonal vanishing, subset naturality, global-section
equivalence, and zero slippage under monotone representational transforms. -/
abbrev Shadow1 : Prop :=
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
     0 ≤ pairSlippage U hm c₁ c₂) ∧
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c : Fin k),
     pairSlippage U hm c c = 0) ∧
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
     pairSlippage U hm c₁ c₂ = 0 ↔ argmaxSet U hm c₁ ⊆ argmaxSet U hm c₂) ∧
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (aStar : Fin m),
     IsGlobalSection U hm aStar ↔ ∀ c : Fin k, actionSlippage U hm c aStar = 0) ∧
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
     (∀ a b : Fin m, U c₁ a ≤ U c₁ b → U c₂ a ≤ U c₂ b) →
     pairSlippage U hm c₁ c₂ = 0)

/-- Target-range upper bound, triangle inequality along gap-contractive monotone
refinements, and universal Lawvere sup-metric triangle bound. -/
abbrev Shadow2 : Prop :=
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ : Fin k),
     pairSlippage U hm c₁ c₂ ≤ conceptionRange U hm c₂) ∧
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ c₃ : Fin k),
     (∀ a b : Fin m, U c₂ a ≤ U c₂ b → U c₃ b - U c₃ a ≤ U c₂ b - U c₂ a) →
     pairSlippage U hm c₁ c₃ ≤ pairSlippage U hm c₁ c₂ + pairSlippage U hm c₂ c₃) ∧
  (∀ {k m : ℕ} (U : Fin k → Fin m → ℚ) (hm : 0 < m) (c₁ c₂ c₃ : Fin k),
     pairSlippage U hm c₁ c₃ ≤
       2 * conceptionSupDist U hm c₁ c₂ + 2 * conceptionSupDist U hm c₂ c₃)

/-- Convex stability of global sections and constructive conservation trolley counterexample
with empty global sections and strictly positive bidirectional slippage (`= 6`). -/
abbrev Shadow3 : Prop :=
  (∀ {k m : ℕ} {U : Fin k → Fin m → ℚ} {hm : 0 < m} {aStar : Fin m} {w : Fin k → ℚ},
     IsGlobalSection U hm aStar →
     (∀ c : Fin k, 0 ≤ w c) →
     (∑ c : Fin k, w c = 1) →
     (∀ a : Fin m, convexConceptionScore U w a ≤ convexConceptionScore U w aStar) ∧
     (∀ lo : ℚ, (∀ c : Fin k, lo ≤ U c aStar) → lo ≤ convexConceptionScore U w aStar)) ∧
  ((¬ ∃ a : Fin 2, IsGlobalSection trolleyPayoffs (by decide) a) ∧
   0 < pairSlippage trolleyPayoffs (by decide) 0 1 ∧
   0 < pairSlippage trolleyPayoffs (by decide) 1 0 ∧
   pairSlippage trolleyPayoffs (by decide) 0 1 = 6 ∧
   pairSlippage trolleyPayoffs (by decide) 1 0 = 6)

/-- Accepted `"conception-slippage/1"` certificates soundly certify exact slippage bounds,
range bounds, zero-slippage subpresheaf inclusion, global-section convex optimality, and
absence of global sections when `globalSection = none`. -/
abbrev Shadow4 : Prop :=
  ∀ r : RawConceptionSlippage, checkConceptionSlippage r = true →
    0 < r.nConceptions ∧
    ∃ ha : 0 < r.nActions,
      0 ≤ r.exactMaxSlippage ∧
      r.exactMaxSlippage ≤ r.claimedMaxSlippage ∧
      (∀ e : ℕ × ℕ, e ∈ r.restrictions →
        ∃ (hs : e.1 < r.nConceptions) (hd : e.2 < r.nConceptions),
          0 ≤ pairSlippage r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩ ∧
          pairSlippage r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩ ≤ r.exactMaxSlippage ∧
          pairSlippage r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩ ≤ conceptionRange r.U ha ⟨e.2, hd⟩) ∧
      (r.exactMaxSlippage = 0 →
        ∀ e : ℕ × ℕ, e ∈ r.restrictions →
          ∀ (hs : e.1 < r.nConceptions) (hd : e.2 < r.nConceptions),
            argmaxSet r.U ha ⟨e.1, hs⟩ ⊆ argmaxSet r.U ha ⟨e.2, hd⟩) ∧
      (∀ idx : ℕ, r.globalSection = some idx →
        ∃ hlt : idx < r.nActions,
          IsGlobalSection r.U ha ⟨idx, hlt⟩ ∧
          (∀ c : Fin r.nConceptions, actionSlippage r.U ha c ⟨idx, hlt⟩ = 0) ∧
          (∀ w : Fin r.nConceptions → ℚ, (∀ c, 0 ≤ w c) → (∑ c, w c = 1) →
            ∀ a : Fin r.nActions,
              convexConceptionScore r.U w a ≤ convexConceptionScore r.U w ⟨idx, hlt⟩)) ∧
      (r.globalSection = none → ∀ a : Fin r.nActions, ¬ IsGlobalSection r.U ha a)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-Pass anchor: `Wave8ContestedConcepts.lean` and `Wave5Checkers.lean` prove `Candidate`. -/
theorem anchor : Candidate :=
  ⟨⟨fun U hm c₁ c₂ => slippage_nonneg U hm c₁ c₂,
    fun U hm c => pairSlippage_self U hm c,
    fun U hm c₁ c₂ => pairSlippage_eq_zero_iff_subset U hm c₁ c₂,
    fun U hm aStar => global_section_iff_zero_slippage_all U hm aStar,
    fun U hm c₁ c₂ hmono => monotone_transform_zero_slippage U hm c₁ c₂ hmono⟩,
   ⟨fun U hm c₁ c₂ => slippage_bounded_by_range U hm c₁ c₂,
    fun U hm c₁ c₂ c₃ hmono => slippage_triangle_inequality U hm c₁ c₂ c₃ hmono,
    fun U hm c₁ c₂ c₃ => slippage_triangle_sup_dist U hm c₁ c₂ c₃⟩,
   ⟨fun hgs hw_nn hw_sum => convex_conception_preserves_global_section hgs hw_nn hw_sum,
    strict_trolley_no_global_section⟩,
   fun r h => RawConceptionSlippage.accepts_sound r h⟩

end CategoricalEcologyProofs.Shadows.Wave8ContestedConcepts
