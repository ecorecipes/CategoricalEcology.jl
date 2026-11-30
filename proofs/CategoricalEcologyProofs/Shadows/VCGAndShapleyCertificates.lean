import CategoricalEcologyProofs.Certificate.Wave5Checkers

/-!
# SA-Pass shadow module: Soundness of VCG & Shapley/Core JSON certificate checkers

Claim `ce.cert-vcg-shapley`, from `RawVCG.accepts_sound` and `RawShapleyCore.accepts_sound`.
Splits VCG efficiency, Clarke pivot payment, IR, DSIC, and Shapley/bidirectional Core into
atomic semantic shadows.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.VCGAndShapleyCertificates

open Finset CategoricalEcologyProofs.Certificate

abbrev Candidate : Prop :=
  (∀ r : RawVCG, checkVCG r = true →
    (∀ S : Fin r.n → Bool, r.welfareOf S ≤ r.welfareOf r.win) ∧
    (∀ i : Fin r.n, r.pay i = if r.win i then r.bid i + (r.welfareOf r.win - r.optWelfareWithout i) else 0) ∧
    (∀ i : Fin r.n, r.win i = true → r.bid i ≤ r.pay i) ∧
    (∀ (i : Fin r.n) (altBid : ℚ) (S : Fin r.n → Bool),
      r.devSurplus i altBid S ≤ r.pay i - (if r.win i then r.bid i else 0))) ∧
  (∀ r : RawShapleyCore, checkShapleyCore r = true →
    r.val 0 = 0 ∧
    (∀ i : Fin r.nPlayers, r.phi i = r.exactShapley i) ∧
    (∑ i : Fin r.nPlayers, r.phi i = r.val (2 ^ r.nPlayers - 1)) ∧
    (r.inCore = true ↔ ∀ mask : Fin (2 ^ r.nPlayers), r.val mask.val ≤ r.coalitionSum mask.val))

/-- Accepted VCG certificates guarantee global allocative efficiency and Clarke pivot payments. -/
abbrev Shadow1 : Prop :=
  ∀ r : RawVCG, checkVCG r = true →
    (∀ S : Fin r.n → Bool, r.welfareOf S ≤ r.welfareOf r.win) ∧
    (∀ i : Fin r.n, r.pay i = if r.win i then r.bid i + (r.welfareOf r.win - r.optWelfareWithout i) else 0)

/-- Accepted VCG certificates guarantee individual rationality and dominant-strategy truthfulness. -/
abbrev Shadow2 : Prop :=
  ∀ r : RawVCG, checkVCG r = true →
    (∀ i : Fin r.n, r.win i = true → r.bid i ≤ r.pay i) ∧
    (∀ (i : Fin r.n) (altBid : ℚ) (S : Fin r.n → Bool),
      r.devSurplus i altBid S ≤ r.pay i - (if r.win i then r.bid i else 0))

/-- Accepted Shapley/Core certificates certify `v(∅) = 0`, exact Shapley values, and efficiency. -/
abbrev Shadow3 : Prop :=
  ∀ r : RawShapleyCore, checkShapleyCore r = true →
    r.val 0 = 0 ∧
    (∀ i : Fin r.nPlayers, r.phi i = r.exactShapley i) ∧
    (∑ i : Fin r.nPlayers, r.phi i = r.val (2 ^ r.nPlayers - 1))

/-- Accepted Shapley/Core certificates certify bidirectional Core membership (both sound & complete). -/
abbrev Shadow4 : Prop :=
  ∀ r : RawShapleyCore, checkShapleyCore r = true →
    (r.inCore = true → ∀ mask : Fin (2 ^ r.nPlayers), r.val mask.val ≤ r.coalitionSum mask.val) ∧
    ((∀ mask : Fin (2 ^ r.nPlayers), r.val mask.val ≤ r.coalitionSum mask.val) → r.inCore = true)

theorem forward1 : Candidate → Shadow1 := fun hc r h =>
  ⟨(hc.1 r h).1, (hc.1 r h).2.1⟩

theorem forward2 : Candidate → Shadow2 := fun hc r h =>
  ⟨(hc.1 r h).2.2.1, (hc.1 r h).2.2.2⟩

theorem forward3 : Candidate → Shadow3 := fun hc r h =>
  ⟨(hc.2 r h).1, (hc.2 r h).2.1, (hc.2 r h).2.2.1⟩

theorem forward4 : Candidate → Shadow4 := fun hc r h =>
  ⟨(hc.2 r h).2.2.2.mp, (hc.2 r h).2.2.2.mpr⟩

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 =>
    ⟨fun r h => ⟨(s1 r h).1, (s1 r h).2, (s2 r h).1, (s2 r h).2⟩,
     fun r h => ⟨(s3 r h).1, (s3 r h).2.1, (s3 r h).2.2, ⟨(s4 r h).1, (s4 r h).2⟩⟩⟩

/-- SA-Pass anchor: `Wave5Checkers.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun r h => RawVCG.accepts_sound r h,
   fun r h => RawShapleyCore.accepts_sound r h⟩

end CategoricalEcologyProofs.Shadows.VCGAndShapleyCertificates
