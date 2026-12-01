import CategoricalEcologyProofs.Certificate.Wave5Checkers

/-!
# SA-Pass shadow module: Soundness of Wave 5b Bottleneck-Ne & Bipartite Modularity certificates

Claim `ce.cert-wave5b`, from `RawBottleneckNeBound.accepts_sound` and
`RawBipartiteModularityNull.accepts_sound`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.Wave5bCertificates

open Finset CategoricalEcologyProofs CategoricalEcologyProofs.Certificate

abbrev Candidate : Prop :=
  (∀ r : RawBottleneckNeBound, checkBottleneckNeBound r = true →
    0 < r.exactRetention ∧
    r.exactRetention ≤ 1 ∧
    0 < r.harmonicNe ∧
    r.exactRetention = cumRetentionRat r.ploidy r.neValues ∧
    r.harmonicRetentionPow = (1 - 1 / ((r.ploidy : ℚ) * r.harmonicNe)) ^ r.neValues.length ∧
    r.exactRetention ≤ r.harmonicRetentionPow) ∧
  (∀ r : RawBipartiteModularityNull, checkBipartiteModularityNull r = true →
    (∀ i : Fin r.nRows, ∑ j : Fin r.nCols, barberMatrix r.mat i j = 0) ∧
    (∀ j : Fin r.nCols, ∑ i : Fin r.nRows, barberMatrix r.mat i j = 0) ∧
    (∑ i : Fin r.nRows, ∑ j : Fin r.nCols, barberMatrix r.mat i j = 0) ∧
    (∀ g : ℕ, barberModularity r.mat (fun _ => g) (fun _ => g) = 0) ∧
    r.totalWeight = CategoricalEcologyProofs.totalWeight r.mat ∧
    r.modularity = barberModularity r.mat r.rMod r.cMod ∧
    (-1 ≤ r.modularity ∧ r.modularity ≤ 1) ∧
    |r.modularity| ≤ 1)

/-- Accepted `"bottleneck-ne-bound/1"` certificates satisfy `0 < exactRetention ≤ 1`,
`0 < harmonicNe`, and match the exact rational retention and harmonic-power definitions. -/
abbrev Shadow1 : Prop :=
  ∀ r : RawBottleneckNeBound, checkBottleneckNeBound r = true →
    0 < r.exactRetention ∧
    r.exactRetention ≤ 1 ∧
    0 < r.harmonicNe ∧
    r.exactRetention = cumRetentionRat r.ploidy r.neValues ∧
    r.harmonicRetentionPow = (1 - 1 / ((r.ploidy : ℚ) * r.harmonicNe)) ^ r.neValues.length

/-- Accepted `"bottleneck-ne-bound/1"` certificates derive the AM-GM bottleneck bound
`exactRetention ≤ harmonicRetentionPow` (equivalent to `N_e^(T),exact ≤ N_e^(T),harmonic`). -/
abbrev Shadow2 : Prop :=
  ∀ r : RawBottleneckNeBound, checkBottleneckNeBound r = true →
    r.exactRetention ≤ r.harmonicRetentionPow

/-- Accepted `"bipartite-modularity-null/1"` certificates derive exact Barber null-model
zero row sums, column sums, total sum, and trivial single-module `Q_B = 0`. -/
abbrev Shadow3 : Prop :=
  ∀ r : RawBipartiteModularityNull, checkBipartiteModularityNull r = true →
    (∀ i : Fin r.nRows, ∑ j : Fin r.nCols, barberMatrix r.mat i j = 0) ∧
    (∀ j : Fin r.nCols, ∑ i : Fin r.nRows, barberMatrix r.mat i j = 0) ∧
    (∑ i : Fin r.nRows, ∑ j : Fin r.nCols, barberMatrix r.mat i j = 0) ∧
    (∀ g : ℕ, barberModularity r.mat (fun _ => g) (fun _ => g) = 0)

/-- Accepted `"bipartite-modularity-null/1"` certificates certify exact `totalWeight`,
exact `modularity`, and `-1 ≤ Q_B ≤ 1` (`|Q_B| ≤ 1`). -/
abbrev Shadow4 : Prop :=
  ∀ r : RawBipartiteModularityNull, checkBipartiteModularityNull r = true →
    r.totalWeight = CategoricalEcologyProofs.totalWeight r.mat ∧
    r.modularity = barberModularity r.mat r.rMod r.cMod ∧
    (-1 ≤ r.modularity ∧ r.modularity ≤ 1) ∧
    |r.modularity| ≤ 1

theorem forward1 : Candidate → Shadow1 := fun hc r h =>
  let ⟨h1, h2, h3, h4, h5, _⟩ := hc.1 r h
  ⟨h1, h2, h3, h4, h5⟩

theorem forward2 : Candidate → Shadow2 := fun hc r h => (hc.1 r h).2.2.2.2.2

theorem forward3 : Candidate → Shadow3 := fun hc r h =>
  let ⟨h1, h2, h3, h4, _⟩ := hc.2 r h
  ⟨h1, h2, h3, h4⟩

theorem forward4 : Candidate → Shadow4 := fun hc r h => (hc.2 r h).2.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro s1 s2 s3 s4
  refine ⟨fun r h => ?_, fun r h => ?_⟩
  · rcases s1 r h with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, s2 r h⟩
  · rcases s3 r h with ⟨h1, h2, h3, h4⟩
    rcases s4 r h with ⟨h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- SA-Pass anchor: `Wave5Checkers.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun r h => RawBottleneckNeBound.accepts_sound r h,
   fun r h => RawBipartiteModularityNull.accepts_sound r h⟩

end CategoricalEcologyProofs.Shadows.Wave5bCertificates
