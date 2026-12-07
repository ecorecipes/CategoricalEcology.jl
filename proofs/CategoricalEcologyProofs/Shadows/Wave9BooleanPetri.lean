import CategoricalEcologyProofs.Certificate.Wave5Checkers

/-!
# SA-Pass shadow module: Wave 9 Boolean-to-Petri Correspondence & `"boolean-petri-correspondence/1"`

Claim `ce.wave9-boolean-petri`, from `CategoricalEcologyProofs.Finite.Wave9BooleanPetri`
and `RawBooleanPetri.accepts_sound`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Shadows.Wave9BooleanPetri

open Finset CategoricalEcologyProofs CategoricalEcologyProofs.Certificate

abbrev Candidate : Prop :=
  -- Shadow 1: Complementary P-invariant, minterm partition of unity & exact MassAction = BooleCube
  ((∀ {n : ℕ} (i j : Fin n) (row : Fin n → Bool) (active : Bool)
        (m : Fin n × Bool → ℚ) (rate : ℚ),
      (mintermStoich i row active (j, false) + mintermStoich i row active (j, true) = 0) ∧
      ((m (j, false) + rate * mintermStoich i row active (j, false)) +
        (m (j, true) + rate * mintermStoich i row active (j, true)) =
          m (j, false) + m (j, true))) ∧
   (∀ (d : ℕ) (x : Fin d → ℚ), ∑ b : Fin d → Bool, mintermWeight b x = 1) ∧
   (∀ {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool) (tau x : Fin n → ℚ) (i : Fin n),
      mintermMassActionRhs B tau x i = booleCubeRhs B tau x i) ∧
   (∀ {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool) (tau x : Fin n → ℚ) (i : Fin n),
      petriMintermRhs B tau x i = booleCubeRhs B tau x i)) ∧
  -- Shadow 2: Vertex fixed-point equivalence, trap-space face invariance & NOT counterexample
  ((∀ {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool) (tau : Fin n → ℚ),
      (∀ i : Fin n, 0 < tau i) →
      ∀ (b : Fin n → Bool) (i : Fin n),
        B i b = b i ↔ booleCubeRhs B tau (vertexRat b) i = 0) ∧
   (∀ {d : ℕ} (B : (Fin d → Bool) → Bool) (sub : Fin d → Option Bool) (c : Bool),
      (∀ b : Fin d → Bool, InSubspaceBool sub b → B b = c) →
      ∀ x : Fin d → ℚ, InSubspaceRat sub x → booleCubePoly B x = boolToRat c) ∧
   ((∀ b : Fin 1 → Bool, ¬ (∀ i : Fin 1, notRule i b = b i)) ∧
    (∀ x : Fin 1 → ℚ, booleCubeRhs notRule (fun _ => 1) x 0 = 1 - 2 * x 0) ∧
    (∀ x : Fin 1 → ℚ, booleCubeRhs notRule (fun _ => 1) x 0 = 0 ↔ x 0 = 1 / 2) ∧
    (booleCubePartial (notRule 0) 0 (fun _ => 1 / 2) - 1 = -2 ∧ (-2 : ℚ) < 0))) ∧
  -- Shadow 3: Unate monotonicity / exact sign-functor compatibility on [0, 1]^d
  ((∀ {d : ℕ} (B : (Fin d → Bool) → Bool) (j : Fin d),
      (∀ b : Fin d → Bool,
        B (Function.update b j false) = true → B (Function.update b j true) = true) →
      ∀ x : Fin d → ℚ, (∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1) →
        0 ≤ booleCubePartial B j x) ∧
   (∀ {d : ℕ} (B : (Fin d → Bool) → Bool) (j : Fin d),
      (∀ b : Fin d → Bool,
        B (Function.update b j true) = true → B (Function.update b j false) = true) →
      ∀ x : Fin d → ℚ, (∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1) →
        booleCubePartial B j x ≤ 0)) ∧
  -- Shadow 4: Soundness of `"boolean-petri-correspondence/1"` certificate checker
  (∀ r : RawBooleanPetri, checkBooleanPetri r = true →
    0 < r.nVars ∧
    (∀ i : Fin r.nVars, 0 < r.tauVec i) ∧
    (∀ i : Fin r.nVars, 0 ≤ r.xVec i ∧ r.xVec i ≤ 1) ∧
    (∀ (i j : Fin r.nVars) (row : Fin r.nVars → Bool) (m : Fin r.nVars × Bool → ℚ) (rate : ℚ),
      (m (j, false) + rate * mintermStoich i row (r.B i row) (j, false)) +
        (m (j, true) + rate * mintermStoich i row (r.B i row) (j, true)) =
          m (j, false) + m (j, true)) ∧
    (∀ i : Fin r.nVars,
      r.petriRhsVec i = r.boolecubeRhsVec i ∧
      r.petriRhsVec i = petriMintermRhs r.B r.tauVec r.xVec i ∧
      r.boolecubeRhsVec i = booleCubeRhs r.B r.tauVec r.xVec i) ∧
    (∀ (x : Fin r.nVars → ℚ) (i : Fin r.nVars),
      petriMintermRhs r.B r.tauVec x i = booleCubeRhs r.B r.tauVec x i) ∧
    (∀ b : Fin r.nVars → Bool,
      ((maskOfBits b ∈ r.fixedPoints) ↔ (∀ i : Fin r.nVars, r.B i b = b i)) ∧
      ((∀ i : Fin r.nVars, r.B i b = b i) ↔
        (∀ i : Fin r.nVars, booleCubeRhs r.B r.tauVec (vertexRat b) i = 0)) ∧
      ((∀ i : Fin r.nVars, r.B i b = b i) ↔
        (∀ i : Fin r.nVars, petriMintermRhs r.B r.tauVec (vertexRat b) i = 0))))

/-- Complementary P-invariant conservation, minterm partition of unity, and exact algebraic
and Petri-arc mass-action equality with BooleCube. -/
abbrev Shadow1 : Prop :=
  (∀ {n : ℕ} (i j : Fin n) (row : Fin n → Bool) (active : Bool)
      (m : Fin n × Bool → ℚ) (rate : ℚ),
    (mintermStoich i row active (j, false) + mintermStoich i row active (j, true) = 0) ∧
    ((m (j, false) + rate * mintermStoich i row active (j, false)) +
      (m (j, true) + rate * mintermStoich i row active (j, true)) =
        m (j, false) + m (j, true))) ∧
  (∀ (d : ℕ) (x : Fin d → ℚ), ∑ b : Fin d → Bool, mintermWeight b x = 1) ∧
  (∀ {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool) (tau x : Fin n → ℚ) (i : Fin n),
    mintermMassActionRhs B tau x i = booleCubeRhs B tau x i) ∧
  (∀ {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool) (tau x : Fin n → ℚ) (i : Fin n),
    petriMintermRhs B tau x i = booleCubeRhs B tau x i)

/-- Boolean vertex fixed-point correspondence, continuous trap-space face invariance, and
constructive 1-node `NOT` cycle-vs-interior-equilibrium counterexample. -/
abbrev Shadow2 : Prop :=
  (∀ {n : ℕ} (B : Fin n → (Fin n → Bool) → Bool) (tau : Fin n → ℚ),
    (∀ i : Fin n, 0 < tau i) →
    ∀ (b : Fin n → Bool) (i : Fin n),
      B i b = b i ↔ booleCubeRhs B tau (vertexRat b) i = 0) ∧
  (∀ {d : ℕ} (B : (Fin d → Bool) → Bool) (sub : Fin d → Option Bool) (c : Bool),
    (∀ b : Fin d → Bool, InSubspaceBool sub b → B b = c) →
    ∀ x : Fin d → ℚ, InSubspaceRat sub x → booleCubePoly B x = boolToRat c) ∧
  ((∀ b : Fin 1 → Bool, ¬ (∀ i : Fin 1, notRule i b = b i)) ∧
   (∀ x : Fin 1 → ℚ, booleCubeRhs notRule (fun _ => 1) x 0 = 1 - 2 * x 0) ∧
   (∀ x : Fin 1 → ℚ, booleCubeRhs notRule (fun _ => 1) x 0 = 0 ↔ x 0 = 1 / 2) ∧
   (booleCubePartial (notRule 0) 0 (fun _ => 1 / 2) - 1 = -2 ∧ (-2 : ℚ) < 0))

/-- Unate positive/negative sign-functor compatibility of multilinear BooleCube partial
derivatives on `[0, 1]^d`. -/
abbrev Shadow3 : Prop :=
  (∀ {d : ℕ} (B : (Fin d → Bool) → Bool) (j : Fin d),
    (∀ b : Fin d → Bool,
      B (Function.update b j false) = true → B (Function.update b j true) = true) →
    ∀ x : Fin d → ℚ, (∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1) →
      0 ≤ booleCubePartial B j x) ∧
  (∀ {d : ℕ} (B : (Fin d → Bool) → Bool) (j : Fin d),
    (∀ b : Fin d → Bool,
      B (Function.update b j true) = true → B (Function.update b j false) = true) →
    ∀ x : Fin d → ℚ, (∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1) →
      booleCubePartial B j x ≤ 0)

/-- Accepted `"boolean-petri-correspondence/1"` certificates soundly certify complementary
P-invariants, universal Petri-to-BooleCube equality, and 3-way vertex fixed-point
equivalence across all `2^n` Boolean corners. -/
abbrev Shadow4 : Prop :=
  ∀ r : RawBooleanPetri, checkBooleanPetri r = true →
    0 < r.nVars ∧
    (∀ i : Fin r.nVars, 0 < r.tauVec i) ∧
    (∀ i : Fin r.nVars, 0 ≤ r.xVec i ∧ r.xVec i ≤ 1) ∧
    (∀ (i j : Fin r.nVars) (row : Fin r.nVars → Bool) (m : Fin r.nVars × Bool → ℚ) (rate : ℚ),
      (m (j, false) + rate * mintermStoich i row (r.B i row) (j, false)) +
        (m (j, true) + rate * mintermStoich i row (r.B i row) (j, true)) =
          m (j, false) + m (j, true)) ∧
    (∀ i : Fin r.nVars,
      r.petriRhsVec i = r.boolecubeRhsVec i ∧
      r.petriRhsVec i = petriMintermRhs r.B r.tauVec r.xVec i ∧
      r.boolecubeRhsVec i = booleCubeRhs r.B r.tauVec r.xVec i) ∧
    (∀ (x : Fin r.nVars → ℚ) (i : Fin r.nVars),
      petriMintermRhs r.B r.tauVec x i = booleCubeRhs r.B r.tauVec x i) ∧
    (∀ b : Fin r.nVars → Bool,
      ((maskOfBits b ∈ r.fixedPoints) ↔ (∀ i : Fin r.nVars, r.B i b = b i)) ∧
      ((∀ i : Fin r.nVars, r.B i b = b i) ↔
        (∀ i : Fin r.nVars, booleCubeRhs r.B r.tauVec (vertexRat b) i = 0)) ∧
      ((∀ i : Fin r.nVars, r.B i b = b i) ↔
        (∀ i : Fin r.nVars, petriMintermRhs r.B r.tauVec (vertexRat b) i = 0)))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

/-- SA-Pass anchor: `Wave9BooleanPetri.lean` and `Wave5Checkers.lean` prove `Candidate`. -/
theorem anchor : Candidate :=
  ⟨⟨fun i j row active m rate => petri_complementary_pinvariant i j row active m rate,
    fun d x => minterm_partition_of_unity d x,
    fun B tau x i => mass_action_minterm_eq_boolecube B tau x i,
    fun B tau x i => petri_mass_action_eq_boolecube B tau x i⟩,
   ⟨fun B tau htau b i => boolecube_vertex_fixed_point_iff B tau htau b i,
    fun B sub c htrap x hx => trap_space_face_invariant B sub c htrap x hx,
    not_cycle_smooth_fixed_point⟩,
   ⟨fun B j hmono x hx => unate_positive_partial_nonneg B j hmono x hx,
    fun B j hanti x hx => unate_negative_partial_nonpos B j hanti x hx⟩,
   fun r h => RawBooleanPetri.accepts_sound r h⟩

end CategoricalEcologyProofs.Shadows.Wave9BooleanPetri
