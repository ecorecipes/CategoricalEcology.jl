import CategoricalEcologyProofs.Finite.EffectivePopulationSize

/-!
# SA-Pass shadow module: Effective Population Size bottleneck retention & adaptive variance

Claim `ce.effective-size-bottleneck`, from `cumRetention_nil`, `cumRetention_append`,
`cumRetention_pos`, `cumRetention_le_one`, `cumRetention_mono`,
`cumRetention_le_harmonic_pow`, `cumRetention_le_harmonicNe_pow`,
`adaptiveVariance_nonneg`, `adaptiveVariance_scale`, `adaptiveVariance_mono_loewner`,
`adaptiveVariance_scalar_drift`, and `adaptiveVariance_scalar_drift_ratio`.

Every atomic shadow unfolds `cumRetention`, `harmonicNe`, `adaptiveVariance`, and `IsPSD`
directly into explicit list-product and double-sum expressions.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.EffectiveSizeBottleneck

open Finset CategoricalEcologyProofs

abbrev Candidate : Prop :=
  (∀ ploidy : ℕ,
    cumRetention ploidy [] = 1 ∧
    ∀ xs ys : List ℝ,
      cumRetention ploidy (xs ++ ys) = cumRetention ploidy xs * cumRetention ploidy ys) ∧
  (∀ ploidy : ℕ, 1 ≤ ploidy →
    (∀ nes : List ℝ, (∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) →
      0 < cumRetention ploidy nes ∧ cumRetention ploidy nes ≤ 1) ∧
    (∀ xs ys : List ℝ, (∀ x ∈ xs, (1 : ℝ) / (ploidy : ℝ) < x) →
      List.Forall₂ (· ≤ ·) xs ys → cumRetention ploidy xs ≤ cumRetention ploidy ys)) ∧
  (∀ ploidy : ℕ, 1 ≤ ploidy → ∀ nes : List ℝ, nes ≠ [] →
    (∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) →
      cumRetention ploidy nes ≤
        (1 - (nes.map fun n => 1 / ((ploidy : ℝ) * n)).sum / (nes.length : ℝ)) ^ nes.length ∧
      cumRetention ploidy nes ≤
        (1 - 1 / ((ploidy : ℝ) * harmonicNe nes)) ^ nes.length) ∧
  (∀ {I : Type} [Fintype I] (G G' : I → I → ℝ) (β : I → ℝ) (c r : ℝ),
    (IsPSD G → 0 ≤ adaptiveVariance G β) ∧
    adaptiveVariance G (fun i => c * β i) = c ^ 2 * adaptiveVariance G β ∧
    (IsPSD (fun i j => G i j - G' i j) → adaptiveVariance G' β ≤ adaptiveVariance G β) ∧
    adaptiveVariance (fun i j => r * G i j) β = r * adaptiveVariance G β ∧
    (0 < adaptiveVariance G β →
      adaptiveVariance (fun i j => r * G i j) β / adaptiveVariance G β = r))

/-- Monoidal homomorphism: empty trajectory retains `1` and trajectory concatenation
multiplies per-generation retention products. -/
abbrev Shadow1 : Prop :=
  ∀ ploidy : ℕ,
    (([] : List ℝ).map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod = 1 ∧
    ∀ xs ys : List ℝ,
      ((xs ++ ys).map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod =
        (xs.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod *
          (ys.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod

/-- Bounds `(0, 1]` and pointwise monotonicity of the cumulative retention product whenever
`ploidy ≥ 1` and every `N_e(t) > 1 / ploidy`. -/
abbrev Shadow2 : Prop :=
  ∀ ploidy : ℕ, 1 ≤ ploidy →
    (∀ nes : List ℝ, (∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) →
      0 < (nes.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod ∧
      (nes.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod ≤ 1) ∧
    (∀ xs ys : List ℝ, (∀ x ∈ xs, (1 : ℝ) / (ploidy : ℝ) < x) →
      List.Forall₂ (· ≤ ·) xs ys →
        (xs.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod ≤
          (ys.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod)

/-- Exact bottleneck AM-GM upper bound: cumulative retention is bounded above by both the
average-drift and harmonic-mean constant-`N_e` retention powers. -/
abbrev Shadow3 : Prop :=
  ∀ ploidy : ℕ, 1 ≤ ploidy → ∀ nes : List ℝ, nes ≠ [] →
    (∀ n ∈ nes, (1 : ℝ) / (ploidy : ℝ) < n) →
      (nes.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod ≤
        (1 - (nes.map fun n => 1 / ((ploidy : ℝ) * n)).sum / (nes.length : ℝ)) ^ nes.length ∧
      (nes.map fun n => 1 - 1 / ((ploidy : ℝ) * n)).prod ≤
        (1 - 1 / ((ploidy : ℝ) * ((nes.length : ℝ) / (nes.map fun n => 1 / n).sum))) ^ nes.length

/-- Directional adaptive variance quadratic form `∑_i ∑_j β_i G_{ij} β_j`: nonnegativity for
PSD `G`, quadratic scaling `c²`, Loewner monotonicity under `G' ⪯ G`, and direction-independent
scalar drift retention ratio `r`. -/
abbrev Shadow4 : Prop :=
  ∀ {I : Type} [Fintype I] (G G' : I → I → ℝ) (β : I → ℝ) (c r : ℝ),
    ((∀ v : I → ℝ, 0 ≤ ∑ i : I, ∑ j : I, v i * G i j * v j) →
      0 ≤ ∑ i : I, ∑ j : I, β i * G i j * β j) ∧
    (∑ i : I, ∑ j : I, (c * β i) * G i j * (c * β j)) =
      c ^ 2 * ∑ i : I, ∑ j : I, β i * G i j * β j ∧
    ((∀ v : I → ℝ, 0 ≤ ∑ i : I, ∑ j : I, v i * (G i j - G' i j) * v j) →
      (∑ i : I, ∑ j : I, β i * G' i j * β j) ≤ ∑ i : I, ∑ j : I, β i * G i j * β j) ∧
    (∑ i : I, ∑ j : I, β i * (r * G i j) * β j) =
      r * ∑ i : I, ∑ j : I, β i * G i j * β j ∧
    (0 < (∑ i : I, ∑ j : I, β i * G i j * β j) →
      (∑ i : I, ∑ j : I, β i * (r * G i j) * β j) / (∑ i : I, ∑ j : I, β i * G i j * β j) = r)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-Pass anchor: `EffectivePopulationSize.lean` proves `Candidate` as stated. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ploidy
    exact ⟨cumRetention_nil ploidy, cumRetention_append ploidy⟩
  · intro ploidy hp
    exact ⟨fun nes hnes => ⟨cumRetention_pos hp hnes, cumRetention_le_one hp hnes⟩,
           fun _ _ hx hle => cumRetention_mono hp hx hle⟩
  · intro ploidy hp nes hne hnes
    exact ⟨cumRetention_le_harmonic_pow hp hne hnes,
           cumRetention_le_harmonicNe_pow hp hne hnes⟩
  · intro I _ G G' β c r
    exact ⟨fun hG => adaptiveVariance_nonneg hG β,
           adaptiveVariance_scale G β c,
           fun hL => adaptiveVariance_mono_loewner hL β,
           adaptiveVariance_scalar_drift G β r,
           fun hpos => adaptiveVariance_scalar_drift_ratio hpos r⟩

end CategoricalEcologyProofs.Shadows.EffectiveSizeBottleneck
