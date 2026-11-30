import CategoricalEcologyProofs.Certificate.Wave5Checkers

/-!
# SA-Pass shadow module: Soundness of Faith PD & Tropical MTT JSON certificate checkers

Claim `ce.cert-faith-mtt`, from `RawFaithPD.accepts_sound` and
`RawMTTMonotonicity.accepts_sound`. Ensures bounds-checked Faith PD with derived
polymatroid submodularity/subadditivity and strictly positive off-diagonal MTT Bellman
fixed points with derived nonnegativity, uniqueness, triangle inequalities, and
fuel-break delay monotonicity.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.FaithAndMTTCertificates

open CategoricalEcologyProofs CategoricalEcologyProofs.Certificate

abbrev Candidate : Prop :=
  (∀ r : RawFaithPD, checkFaithPD r = true →
    (∀ row ∈ r.support, ∀ e ∈ row, e < r.m) ∧
    (∀ x ∈ r.setA, x < r.n) ∧
    (∀ x ∈ r.setB, x < r.n) ∧
    r.pdA = faithPD r.w r.anc r.finA ∧
    r.pdB = faithPD r.w r.anc r.finB ∧
    r.pdUnion = faithPD r.w r.anc (r.finA ∪ r.finB) ∧
    r.pdInter = faithPD r.w r.anc (r.finA ∩ r.finB) ∧
    r.pdUnion + r.pdInter ≤ r.pdA + r.pdB ∧
    r.pdUnion ≤ r.pdA + r.pdB) ∧
  (∀ r : RawMTTMonotonicity, checkMTTMonotonicity r = true →
    (∀ i j : Fin r.n, r.cBefore i j ≤ r.cAfter i j) ∧
    (∀ u : Fin r.n, 0 ≤ r.tBefore u ∧ 0 ≤ r.tAfter u) ∧
    (∀ v u : Fin r.n, r.tBefore u ≤ r.tBefore v + r.cBefore v u) ∧
    (∀ v u : Fin r.n, r.tAfter u ≤ r.tAfter v + r.cAfter v u) ∧
    (∀ T' : Fin r.n → ℚ, r.isBellmanFP r.cAfter T' → ∀ u, T' u = r.tAfter u) ∧
    (∀ u : Fin r.n, r.tBefore u ≤ r.tAfter u))

/-- Faith PD checker enforces all edge/taxon index bounds and matches exact `faithPD` values. -/
abbrev Shadow1 : Prop :=
  ∀ r : RawFaithPD, checkFaithPD r = true →
    (∀ row ∈ r.support, ∀ e ∈ row, e < r.m) ∧
    (∀ x ∈ r.setA, x < r.n) ∧
    (∀ x ∈ r.setB, x < r.n) ∧
    r.pdA = faithPD r.w r.anc r.finA ∧
    r.pdB = faithPD r.w r.anc r.finB ∧
    r.pdUnion = faithPD r.w r.anc (r.finA ∪ r.finB) ∧
    r.pdInter = faithPD r.w r.anc (r.finA ∩ r.finB)

/-- Faith PD checker derives polymatroid submodularity and subadditivity. -/
abbrev Shadow2 : Prop :=
  ∀ r : RawFaithPD, checkFaithPD r = true →
    r.pdUnion + r.pdInter ≤ r.pdA + r.pdB ∧ r.pdUnion ≤ r.pdA + r.pdB

/-- MTT checker certifies travel-time increase, nonnegative arrivals, and Lawvere triangle laws. -/
abbrev Shadow3 : Prop :=
  ∀ r : RawMTTMonotonicity, checkMTTMonotonicity r = true →
    (∀ i j : Fin r.n, r.cBefore i j ≤ r.cAfter i j) ∧
    (∀ u : Fin r.n, 0 ≤ r.tBefore u ∧ 0 ≤ r.tAfter u) ∧
    (∀ v u : Fin r.n, r.tBefore u ≤ r.tBefore v + r.cBefore v u) ∧
    (∀ v u : Fin r.n, r.tAfter u ≤ r.tAfter v + r.cAfter v u)

/-- MTT checker derives fixed-point uniqueness (ruling out zero cycles) and delay monotonicity. -/
abbrev Shadow4 : Prop :=
  ∀ r : RawMTTMonotonicity, checkMTTMonotonicity r = true →
    (∀ T' : Fin r.n → ℚ, r.isBellmanFP r.cAfter T' → ∀ u, T' u = r.tAfter u) ∧
    (∀ u : Fin r.n, r.tBefore u ≤ r.tAfter u)

theorem forward1 : Candidate → Shadow1 := fun hc r h =>
  let hf := hc.1 r h
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩

theorem forward2 : Candidate → Shadow2 := fun hc r h =>
  let hf := hc.1 r h
  ⟨hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2⟩

theorem forward3 : Candidate → Shadow3 := fun hc r h =>
  let hm := hc.2 r h
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩

theorem forward4 : Candidate → Shadow4 := fun hc r h =>
  let hm := hc.2 r h
  ⟨hm.2.2.2.2.1, hm.2.2.2.2.2⟩

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 =>
    ⟨fun r h =>
      let a := s1 r h
      let b := s2 r h
      ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2, b.1, b.2⟩,
     fun r h =>
      let c := s3 r h
      let d := s4 r h
      ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, d.1, d.2⟩⟩

/-- SA-Pass anchor: `Wave5Checkers.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun r h => RawFaithPD.accepts_sound r h,
   fun r h => RawMTTMonotonicity.accepts_sound r h⟩

end CategoricalEcologyProofs.Shadows.FaithAndMTTCertificates
