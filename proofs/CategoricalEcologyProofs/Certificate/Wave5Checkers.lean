import CategoricalEcologyProofs.Finite.FaithPD
import CategoricalEcologyProofs.Finite.TropicalMTT
import CategoricalEcologyProofs.Finite.OpinionPooling
import CategoricalEcologyProofs.Finite.BlackwellMonitoring
import CategoricalEcologyProofs.Finite.EffectivePopulationSize
import CategoricalEcologyProofs.Finite.BipartiteNetworks
import CategoricalEcologyProofs.Finite.Wave7Categorical
import CategoricalEcologyProofs.Finite.Wave8ContestedConcepts
import CategoricalEcologyProofs.Finite.Wave9BooleanPetri
import DecisionAnalysisProofs.Certificate.Check
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

/-!
# CategoricalEcologyProofs.Certificate.Wave5Checkers

Proved decidable `ℚ`-checkers backing `lake exe check_certificate FILE.json` for all eight
Wave 5 JSON certificate schemas exported by `CategoricalEcology.jl/src/certificates.jl`:

1. `RawVCG` (`"vcg-certificate/1"`): reverse conservation procurement VCG auction
   allocative efficiency, exact Clarke pivot payments, individual rationality, and
   dominant-strategy truthfulness (DSIC) over all `2^n` unconstrained allocations.
2. `RawShapleyCore` (`"shapley-core-certificate/1"`): finite TU cooperative game exact
   Shapley allocation, efficiency, and bidirectional Core membership (`inCore = true ↔ ∀ S, v(S) ≤ ∑_{i ∈ S} φ_i`).
3. `RawFaithPD` (`"faith-pd-submodularity-certificate/1"`): bounds-checked Faith's PD
   exact evaluations with derived polymatroid submodularity and subadditivity.
4. `RawMTTMonotonicity` (`"mtt-monotonicity-certificate/1"`): strictly positive off-diagonal
   anisotropic wildfire MTT Bellman fixed points with derived nonnegativity, uniqueness,
   full Lawvere triangle inequality, and fuel-break monotonicity `tBefore ≤ tAfter`.
5. `RawPoolingBayesianity` (`"pooling-bayesianity-certificate/1"`): exact rational external
   Bayesianity of integer-exponent product pooling (`pool ∘ update_L = update_{L^(∑ m)} ∘ pool`).
6. `RawBlackwellMonitoring` (`"blackwell-monitoring-certificate/1"`): exact stochastic
   garbling witness `coarse = garble fine garbling` implying `∀ u p, evsi u p coarse ≤ evsi u p fine`.
7. `RawBottleneckNeBound` (`"bottleneck-ne-bound/1"`): exact rational per-generation `N_e`
   bottleneck retention `Q_T` and harmonic-mean constant-`N_e` upper bound
   `Q_T ≤ (1 - 1 / (ploidy * N_harm))^T` derived from `cumRetentionRat_le_harmonicNe_pow`.
8. `RawBipartiteModularityNull` (`"bipartite-modularity-null/1"`): exact rational Barber
   bipartite modularity with derived zero null-model row/column/total sums, trivial
   single-module `Q_B = 0`, and exact bounds `-1 ≤ Q_B ≤ 1`.
-/

set_option autoImplicit false

namespace CategoricalEcologyProofs.Certificate

open Finset DecisionAnalysisProofs DecisionAnalysisProofs.Certificate CategoricalEcologyProofs

/-! ### 1. VCG reverse conservation auction (`"vcg-certificate/1"`) -/

structure RawVCG where
  benefits : List ℚ
  bids : List ℚ
  winners : List Bool
  payments : List ℚ
  withoutIWelfare : List ℚ
  totalWelfare : ℚ

def RawVCG.n (r : RawVCG) : ℕ := r.benefits.length

def RawVCG.b (r : RawVCG) : Fin r.n → ℚ := vec r.benefits r.n
def RawVCG.bid (r : RawVCG) : Fin r.n → ℚ := vec r.bids r.n
def RawVCG.win (r : RawVCG) : Fin r.n → Bool := fun i => r.winners.getD i.val false
def RawVCG.pay (r : RawVCG) : Fin r.n → ℚ := vec r.payments r.n
def RawVCG.wMinus (r : RawVCG) : Fin r.n → ℚ := vec r.withoutIWelfare r.n

def RawVCG.welfareOf (r : RawVCG) (S : Fin r.n → Bool) : ℚ :=
  ∑ i : Fin r.n, if S i then r.b i - r.bid i else 0

def RawVCG.optWelfare (r : RawVCG) : ℚ :=
  ∑ i : Fin r.n, max 0 (r.b i - r.bid i)

def RawVCG.optWelfareWithout (r : RawVCG) (i : Fin r.n) : ℚ :=
  ∑ j : Fin r.n, if j = i then 0 else max 0 (r.b j - r.bid j)

/-- True quasi-linear surplus for bidder `i` with true cost `r.bid i` under an arbitrary
unconstrained allocation `S` and Clarke pivot payment computed against misreport `altBid`. -/
def RawVCG.devSurplus (r : RawVCG) (i : Fin r.n) (altBid : ℚ) (S : Fin r.n → Bool) : ℚ :=
  let wDev := ∑ j : Fin r.n, if S j then r.b j - (if j = i then altBid else r.bid j) else 0
  let pDev := if S i then altBid + (wDev - r.optWelfareWithout i) else 0
  pDev - (if S i then r.bid i else 0)

def RawVCG.Accepts (r : RawVCG) : Prop :=
  r.bids.length = r.n ∧
  r.winners.length = r.n ∧
  r.payments.length = r.n ∧
  r.withoutIWelfare.length = r.n ∧
  r.totalWelfare = r.welfareOf r.win ∧
  r.welfareOf r.win = r.optWelfare ∧
  (∀ i : Fin r.n, r.wMinus i = r.optWelfareWithout i) ∧
  (∀ i : Fin r.n, r.pay i = if r.win i then r.bid i + (r.totalWelfare - r.wMinus i) else 0) ∧
  (∀ i : Fin r.n, r.win i = true → r.bid i ≤ r.pay i)

instance (r : RawVCG) : Decidable r.Accepts := by
  unfold RawVCG.Accepts; infer_instance

def checkVCG (r : RawVCG) : Bool := decide r.Accepts

/-- Soundness of `"vcg-certificate/1"`: if accepted, the winner allocation maximises total
social welfare over ALL `2^n` allocations `S : Fin n → Bool`, payments satisfy the exact
Clarke pivot rule, every winner enjoys nonnegative surplus (IR), and truthful bidding
weakly dominates every unilateral misreport `altBid` (DSIC). -/
theorem RawVCG.accepts_sound (r : RawVCG) (h : checkVCG r = true) :
    (∀ S : Fin r.n → Bool, r.welfareOf S ≤ r.welfareOf r.win) ∧
    (∀ i : Fin r.n, r.pay i = if r.win i then r.bid i + (r.welfareOf r.win - r.optWelfareWithout i) else 0) ∧
    (∀ i : Fin r.n, r.win i = true → r.bid i ≤ r.pay i) ∧
    (∀ (i : Fin r.n) (altBid : ℚ) (S : Fin r.n → Bool),
      r.devSurplus i altBid S ≤ r.pay i - (if r.win i then r.bid i else 0)) := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨_, _, _, _, htw, hopt, hwm, hpay, hir⟩
  have hmax : ∀ S : Fin r.n → Bool, r.welfareOf S ≤ r.welfareOf r.win := by
    intro S
    rw [hopt]
    unfold RawVCG.welfareOf RawVCG.optWelfare
    refine Finset.sum_le_sum fun j _ => ?_
    cases S j <;> simp
  have hpay' : ∀ i : Fin r.n,
      r.pay i = if r.win i then r.bid i + (r.welfareOf r.win - r.optWelfareWithout i) else 0 := by
    intro i
    rw [hpay i, htw, hwm i]
  refine ⟨hmax, hpay', hir, ?_⟩
  intro i altBid S
  have htruth_nonneg : 0 ≤ r.pay i - (if r.win i then r.bid i else 0) := by
    cases hw : r.win i
    · rw [hpay' i, hw]; simp
    · have := hir i hw; simp; linarith
  have htruth_eq : r.pay i - (if r.win i then r.bid i else 0) =
      r.welfareOf r.win - r.optWelfareWithout i := by
    have hsplit : r.optWelfare - r.optWelfareWithout i = max 0 (r.b i - r.bid i) := by
      unfold RawVCG.optWelfare RawVCG.optWelfareWithout
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    cases hw : r.win i
    · have hzero : r.welfareOf r.win ≤ r.optWelfareWithout i := by
        unfold RawVCG.welfareOf RawVCG.optWelfareWithout
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [hw]
        · simp only [if_neg hji]; cases r.win j <;> simp
      have hge : r.optWelfareWithout i ≤ r.welfareOf r.win := by
        rw [hopt]
        have : 0 ≤ max 0 (r.b i - r.bid i) := le_max_left _ _
        linarith
      rw [hpay' i, hw]; simp; linarith
    · rw [hpay' i, hw]; simp
  unfold RawVCG.devSurplus
  dsimp only
  cases hSi : S i
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_self]
    exact htruth_nonneg
  · simp only [↓reduceIte]
    have hdev_eq :
        altBid + ((∑ j : Fin r.n, if S j then r.b j - (if j = i then altBid else r.bid j) else 0) -
          r.optWelfareWithout i) - r.bid i =
        r.welfareOf S - r.optWelfareWithout i := by
      have hsum_diff :
          (∑ j : Fin r.n, if S j then r.b j - (if j = i then altBid else r.bid j) else 0) +
            (altBid - r.bid i) = r.welfareOf S := by
        unfold RawVCG.welfareOf
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hwf :
            ∑ j : Fin r.n, (if S j then r.b j - r.bid j else 0) =
            (if S i then r.b i - r.bid i else 0) +
              ∑ j ∈ Finset.univ.erase i, (if S j then r.b j - r.bid j else 0) :=
          (Finset.add_sum_erase Finset.univ (fun j => if S j then r.b j - r.bid j else 0)
            (Finset.mem_univ i)).symm
        rw [hwf]
        have hrest :
            (∑ j ∈ Finset.univ.erase i, if S j then r.b j - (if j = i then altBid else r.bid j) else 0) =
            (∑ j ∈ Finset.univ.erase i, if S j then r.b j - r.bid j else 0) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji]
        rw [hrest, hSi]
        simp only [↓reduceIte]
        ring
      linarith
    rw [hdev_eq, htruth_eq]
    have hle := hmax S
    linarith

/-! ### 2. Cooperative TU game Shapley & Core (`"shapley-core-certificate/1"`) -/

structure RawShapleyCore where
  nPlayers : ℕ
  values : List ℚ
  shapley : List ℚ
  inCore : Bool

def RawShapleyCore.val (r : RawShapleyCore) (mask : ℕ) : ℚ :=
  r.values.getD mask 0

def RawShapleyCore.phi (r : RawShapleyCore) (i : Fin r.nPlayers) : ℚ :=
  r.shapley.getD i.val 0

/-- Exact bitmask cardinality of `mask` over `Fin n`. -/
def maskCard (n mask : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => Nat.testBit mask i.val).card

/-- Exact Shapley value over bitmasks `0..2^n - 1` in `ℚ`. -/
def RawShapleyCore.exactShapley (r : RawShapleyCore) (i : Fin r.nPlayers) : ℚ :=
  ∑ mask : Fin (2 ^ r.nPlayers),
    if Nat.testBit mask.val i.val then 0
    else
      let k := maskCard r.nPlayers mask.val
      ((Nat.factorial k * Nat.factorial (r.nPlayers - 1 - k) : ℕ) : ℚ) /
        ((Nat.factorial r.nPlayers : ℕ) : ℚ) *
        (r.val (mask.val + 2 ^ i.val) - r.val mask.val)

def RawShapleyCore.coalitionSum (r : RawShapleyCore) (mask : ℕ) : ℚ :=
  ∑ i : Fin r.nPlayers, if Nat.testBit mask i.val then r.phi i else 0

def RawShapleyCore.Accepts (r : RawShapleyCore) : Prop :=
  1 ≤ r.nPlayers ∧
  r.nPlayers ≤ 8 ∧
  r.values.length = 2 ^ r.nPlayers ∧
  r.shapley.length = r.nPlayers ∧
  r.val 0 = 0 ∧
  (∀ i : Fin r.nPlayers, r.phi i = r.exactShapley i) ∧
  (∑ i : Fin r.nPlayers, r.phi i = r.val (2 ^ r.nPlayers - 1)) ∧
  (r.inCore = true ↔ ∀ mask : Fin (2 ^ r.nPlayers), r.val mask.val ≤ r.coalitionSum mask.val)

instance (r : RawShapleyCore) : Decidable r.Accepts := by
  unfold RawShapleyCore.Accepts; infer_instance

def checkShapleyCore (r : RawShapleyCore) : Bool := decide r.Accepts

/-- Soundness of `"shapley-core-certificate/1"`: if accepted, `phi` is the exact Shapley
allocation satisfying grand-coalition efficiency, and `inCore = true` holds if and only if
every coalition receives at least its stand-alone worth (preventing false negatives as well
as false positives). -/
theorem RawShapleyCore.accepts_sound (r : RawShapleyCore) (h : checkShapleyCore r = true) :
    r.val 0 = 0 ∧
    (∀ i : Fin r.nPlayers, r.phi i = r.exactShapley i) ∧
    (∑ i : Fin r.nPlayers, r.phi i = r.val (2 ^ r.nPlayers - 1)) ∧
    (r.inCore = true ↔ ∀ mask : Fin (2 ^ r.nPlayers), r.val mask.val ≤ r.coalitionSum mask.val) := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨_, _, _, _, hv0, hphi, heff, hcore⟩
  exact ⟨hv0, hphi, heff, hcore⟩

/-! ### 3. Faith's PD polymatroid submodularity (`"faith-pd-submodularity-certificate/1"`) -/

structure RawFaithPD where
  edgeWeights : List ℚ
  support : List (List ℕ)
  setA : List ℕ
  setB : List ℕ
  pdA : ℚ
  pdB : ℚ
  pdUnion : ℚ
  pdInter : ℚ

def RawFaithPD.m (r : RawFaithPD) : ℕ := r.edgeWeights.length
def RawFaithPD.n (r : RawFaithPD) : ℕ := r.support.length

def RawFaithPD.w (r : RawFaithPD) : Fin r.m → ℚ := vec r.edgeWeights r.m

def natListToFinset (k : ℕ) (xs : List ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k => i.val ∈ xs

def RawFaithPD.anc (r : RawFaithPD) (i : Fin r.n) : Finset (Fin r.m) :=
  natListToFinset r.m (r.support.getD i.val [])

def RawFaithPD.finA (r : RawFaithPD) : Finset (Fin r.n) := natListToFinset r.n r.setA
def RawFaithPD.finB (r : RawFaithPD) : Finset (Fin r.n) := natListToFinset r.n r.setB

/-- Checks all index bounds explicitly (preventing silent out-of-range truncation),
nonnegativity of branch weights, and exact `faithPD` evaluations. Submodularity and
subadditivity are NOT checked redundantly — they are proved in `accepts_sound` via
`faithPD_submodular` and `faithPD_subadditive`. -/
def RawFaithPD.Accepts (r : RawFaithPD) : Prop :=
  (∀ row ∈ r.support, ∀ e ∈ row, e < r.m) ∧
  (∀ x ∈ r.setA, x < r.n) ∧
  (∀ x ∈ r.setB, x < r.n) ∧
  (∀ e : Fin r.m, 0 ≤ r.w e) ∧
  r.pdA = faithPD r.w r.anc r.finA ∧
  r.pdB = faithPD r.w r.anc r.finB ∧
  r.pdUnion = faithPD r.w r.anc (r.finA ∪ r.finB) ∧
  r.pdInter = faithPD r.w r.anc (r.finA ∩ r.finB)

instance (r : RawFaithPD) : Decidable r.Accepts := by
  unfold RawFaithPD.Accepts; infer_instance

def checkFaithPD (r : RawFaithPD) : Bool := decide r.Accepts

/-- Soundness of `"faith-pd-submodularity-certificate/1"`: if accepted, every taxon and edge
index is in-bounds, all four PD quantities match `faithPD`, and polymatroid submodularity
and subadditivity follow by `faithPD_submodular` and `faithPD_subadditive`. -/
theorem RawFaithPD.accepts_sound (r : RawFaithPD) (h : checkFaithPD r = true) :
    (∀ row ∈ r.support, ∀ e ∈ row, e < r.m) ∧
    (∀ x ∈ r.setA, x < r.n) ∧
    (∀ x ∈ r.setB, x < r.n) ∧
    r.pdA = faithPD r.w r.anc r.finA ∧
    r.pdB = faithPD r.w r.anc r.finB ∧
    r.pdUnion = faithPD r.w r.anc (r.finA ∪ r.finB) ∧
    r.pdInter = faithPD r.w r.anc (r.finA ∩ r.finB) ∧
    r.pdUnion + r.pdInter ≤ r.pdA + r.pdB ∧
    r.pdUnion ≤ r.pdA + r.pdB := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨hsup, ha, hb, hw, hpa, hpb, hpu, hpi⟩
  refine ⟨hsup, ha, hb, hpa, hpb, hpu, hpi, ?_, ?_⟩
  · rw [hpu, hpi, hpa, hpb]
    exact faithPD_submodular hw r.anc r.finA r.finB
  · rw [hpu, hpa, hpb]
    exact faithPD_subadditive hw r.anc r.finA r.finB

/-! ### 4. Tropical MTT fire-arrival monotonicity (`"mtt-monotonicity-certificate/1"`) -/

structure RawMTTMonotonicity where
  costBefore : List (List ℚ)
  costAfter : List (List ℚ)
  ignitions : List ℕ
  arrivalBefore : List ℚ
  arrivalAfter : List ℚ

def RawMTTMonotonicity.n (r : RawMTTMonotonicity) : ℕ := r.arrivalBefore.length

def RawMTTMonotonicity.cBefore (r : RawMTTMonotonicity) : Fin r.n → Fin r.n → ℚ :=
  table r.costBefore r.n r.n

def RawMTTMonotonicity.cAfter (r : RawMTTMonotonicity) : Fin r.n → Fin r.n → ℚ :=
  table r.costAfter r.n r.n

def RawMTTMonotonicity.tBefore (r : RawMTTMonotonicity) : Fin r.n → ℚ :=
  vec r.arrivalBefore r.n

def RawMTTMonotonicity.tAfter (r : RawMTTMonotonicity) : Fin r.n → ℚ :=
  vec r.arrivalAfter r.n

def RawMTTMonotonicity.isBellmanFP (r : RawMTTMonotonicity)
    (C : Fin r.n → Fin r.n → ℚ) (T : Fin r.n → ℚ) : Prop :=
  IsBellmanFixedPoint (fun u : Fin r.n => u.val ∈ r.ignitions) C T

instance (r : RawMTTMonotonicity) (C : Fin r.n → Fin r.n → ℚ) (T : Fin r.n → ℚ) :
    Decidable (r.isBellmanFP C T) := by
  unfold RawMTTMonotonicity.isBellmanFP IsBellmanFixedPoint; infer_instance

/-- Checks rectangular dimensions, ignition bounds, nonnegative diagonals, strictly positive
off-diagonal travel times (ruling out zero-cost cycles), `cBefore ≤ cAfter`, and both
ignition-anchored Bellman fixed-point equations. Monotonicity `tBefore ≤ tAfter`,
nonnegativity, uniqueness, and Lawvere triangle inequalities are all DERIVED in `accepts_sound`! -/
def RawMTTMonotonicity.Accepts (r : RawMTTMonotonicity) : Prop :=
  0 < r.n ∧
  rect r.costBefore r.n r.n = true ∧
  rect r.costAfter r.n r.n = true ∧
  r.arrivalAfter.length = r.n ∧
  (∀ x ∈ r.ignitions, x < r.n) ∧
  (∃ u : Fin r.n, u.val ∈ r.ignitions) ∧
  (∀ i j : Fin r.n, 0 ≤ r.cBefore i j ∧ r.cBefore i j ≤ r.cAfter i j) ∧
  (∀ i j : Fin r.n, i ≠ j → 0 < r.cBefore i j) ∧
  r.isBellmanFP r.cBefore r.tBefore ∧
  r.isBellmanFP r.cAfter r.tAfter

instance (r : RawMTTMonotonicity) : Decidable r.Accepts := by
  unfold RawMTTMonotonicity.Accepts; infer_instance

def checkMTTMonotonicity (r : RawMTTMonotonicity) : Bool := decide r.Accepts

/-- Soundness of `"mtt-monotonicity-certificate/1"`: if accepted, both arrival surfaces
are the UNIQUE nonnegative ignition-anchored Bellman–Ford fixed points, obey the full
asymmetric Lawvere triangle inequality everywhere, and satisfy fuel-break delay
monotonicity `tBefore ≤ tAfter` as a theorem (`mttBellmanFP_mono_of_pos_offdiag`). -/
theorem RawMTTMonotonicity.accepts_sound (r : RawMTTMonotonicity)
    (h : checkMTTMonotonicity r = true) :
    (∀ i j : Fin r.n, r.cBefore i j ≤ r.cAfter i j) ∧
    (∀ u : Fin r.n, 0 ≤ r.tBefore u ∧ 0 ≤ r.tAfter u) ∧
    (∀ v u : Fin r.n, r.tBefore u ≤ r.tBefore v + r.cBefore v u) ∧
    (∀ v u : Fin r.n, r.tAfter u ≤ r.tAfter v + r.cAfter v u) ∧
    (∀ T' : Fin r.n → ℚ, r.isBellmanFP r.cAfter T' → ∀ u, T' u = r.tAfter u) ∧
    (∀ u : Fin r.n, r.tBefore u ≤ r.tAfter u) := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨hn, _, _, _, _, _, hC, hposB, hfb, hfa⟩
  haveI : Nonempty (Fin r.n) := ⟨⟨0, hn⟩⟩
  have hposA : ∀ i j : Fin r.n, i ≠ j → 0 < r.cAfter i j := fun i j hij =>
    lt_of_lt_of_le (hposB i j hij) (hC i j).2
  have hdiagB : ∀ u : Fin r.n, 0 ≤ r.cBefore u u := fun u => (hC u u).1
  have hdiagA : ∀ u : Fin r.n, 0 ≤ r.cAfter u u := fun u => le_trans (hC u u).1 (hC u u).2
  refine ⟨fun i j => (hC i j).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    exact ⟨mttBellmanFP_nonneg_of_pos_offdiag hposB hfb u,
           mttBellmanFP_nonneg_of_pos_offdiag hposA hfa u⟩
  · exact mttBellmanFP_triangle_all hdiagB hposB hfb
  · exact mttBellmanFP_triangle_all hdiagA hposA hfa
  · intro T' hfp'
    exact mttBellmanFP_unique_of_pos_offdiag hposA hfp' hfa
  · exact mttBellmanFP_mono_of_pos_offdiag (fun v u _ => (hC v u).2) hposA hfb hfa

/-! ### 5. External Bayesianity of product/log pooling (`"pooling-bayesianity-certificate/1"`) -/

structure RawPoolingBayesianity where
  experts : List (List ℚ)
  exponents : List ℕ
  likelihood : List ℚ
  posterior : List ℚ

def RawPoolingBayesianity.nExperts (r : RawPoolingBayesianity) : ℕ := r.experts.length
def RawPoolingBayesianity.nStates (r : RawPoolingBayesianity) : ℕ := r.likelihood.length

def RawPoolingBayesianity.p (r : RawPoolingBayesianity) :
    Fin r.nExperts → Fin r.nStates → ℚ :=
  table r.experts r.nExperts r.nStates

def RawPoolingBayesianity.m (r : RawPoolingBayesianity) : Fin r.nExperts → ℕ :=
  fun k => r.exponents.getD k.val 0

def RawPoolingBayesianity.L (r : RawPoolingBayesianity) : Fin r.nStates → ℚ :=
  vec r.likelihood r.nStates

def RawPoolingBayesianity.post (r : RawPoolingBayesianity) : Fin r.nStates → ℚ :=
  vec r.posterior r.nStates

def RawPoolingBayesianity.Accepts (r : RawPoolingBayesianity) : Prop :=
  0 < r.nExperts ∧
  0 < r.nStates ∧
  rect r.experts r.nExperts r.nStates = true ∧
  r.exponents.length = r.nExperts ∧
  r.posterior.length = r.nStates ∧
  0 < ∑ k : Fin r.nExperts, r.m k ∧
  (∀ k : Fin r.nExperts, (∀ j : Fin r.nStates, 0 < r.p k j) ∧ ∑ j : Fin r.nStates, r.p k j = 1) ∧
  (∀ j : Fin r.nStates, 0 < r.L j) ∧
  (∀ j : Fin r.nStates, r.post j = prodPool (fun k => bayesUpdate (r.p k) r.L) r.m j)

instance (r : RawPoolingBayesianity) : Decidable r.Accepts := by
  unfold RawPoolingBayesianity.Accepts; infer_instance

def checkPoolingBayesianity (r : RawPoolingBayesianity) : Bool := decide r.Accepts

/-- Soundness of `"pooling-bayesianity-certificate/1"`: if accepted, the claimed posterior
equals BOTH update-then-pool AND pool-then-update (by `prodPool_external_bayesianity`). -/
theorem RawPoolingBayesianity.accepts_sound (r : RawPoolingBayesianity)
    (h : checkPoolingBayesianity r = true) :
    ∀ j : Fin r.nStates,
      r.post j = prodPool (fun k => bayesUpdate (r.p k) r.L) r.m j ∧
      r.post j = bayesUpdate (prodPool r.p r.m) (fun θ => r.L θ ^ (∑ k : Fin r.nExperts, r.m k)) j := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨_, hns, _, _, _, _, hexp, hL, hpost⟩
  haveI : Nonempty (Fin r.nStates) := ⟨⟨0, hns⟩⟩
  intro j
  refine ⟨hpost j, ?_⟩
  rw [hpost j]
  exact prodPool_external_bayesianity r.m (fun k θ => (hexp k).1 θ) hL j

/-! ### 6. Blackwell monitoring garbling (`"blackwell-monitoring-certificate/1"`) -/

structure RawBlackwellMonitoring where
  fine : List (List ℚ)
  coarse : List (List ℚ)
  garbling : List (List ℚ)

def RawBlackwellMonitoring.nFine (r : RawBlackwellMonitoring) : ℕ := r.fine.length
def RawBlackwellMonitoring.nCoarse (r : RawBlackwellMonitoring) : ℕ := r.coarse.length
def RawBlackwellMonitoring.nStates (r : RawBlackwellMonitoring) : ℕ :=
  match r.fine with
  | [] => 0
  | row :: _ => row.length

def RawBlackwellMonitoring.kFine (r : RawBlackwellMonitoring) :
    Fin r.nStates → Fin r.nFine → ℚ :=
  kernelOf r.fine r.nStates r.nFine

def RawBlackwellMonitoring.kCoarse (r : RawBlackwellMonitoring) :
    Fin r.nStates → Fin r.nCoarse → ℚ :=
  kernelOf r.coarse r.nStates r.nCoarse

def RawBlackwellMonitoring.kGarb (r : RawBlackwellMonitoring) :
    Fin r.nFine → Fin r.nCoarse → ℚ :=
  kernelOf r.garbling r.nFine r.nCoarse

def RawBlackwellMonitoring.Accepts (r : RawBlackwellMonitoring) : Prop :=
  0 < r.nStates ∧
  0 < r.nFine ∧
  0 < r.nCoarse ∧
  rect r.fine r.nFine r.nStates = true ∧
  rect r.coarse r.nCoarse r.nStates = true ∧
  rect r.garbling r.nCoarse r.nFine = true ∧
  StochasticKernel r.kFine ∧
  StochasticKernel r.kCoarse ∧
  StochasticKernel r.kGarb ∧
  (∀ θ : Fin r.nStates, ∀ y : Fin r.nCoarse,
    r.kCoarse θ y = garble r.kFine r.kGarb θ y)

instance (r : RawBlackwellMonitoring) : Decidable r.Accepts := by
  unfold RawBlackwellMonitoring.Accepts; infer_instance

def checkBlackwellMonitoring (r : RawBlackwellMonitoring) : Bool := decide r.Accepts

/-- Soundness of `"blackwell-monitoring-certificate/1"`: if accepted, `kCoarse` is a genuine
Blackwell garbling of `kFine` and therefore achieves no higher EVSI than `kFine` for EVERY
finite action set `A`, payoff table `u`, and prior `p`. -/
theorem RawBlackwellMonitoring.accepts_sound (r : RawBlackwellMonitoring)
    (h : checkBlackwellMonitoring r = true) :
    IsGarblingOf r.kCoarse r.kFine ∧
    ∀ {A : Type} [Fintype A] [Nonempty A] (u : A → Fin r.nStates → ℚ) (p : Fin r.nStates → ℚ),
      evsi u p r.kCoarse ≤ evsi u p r.kFine := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨_, _, _, _, _, _, _, _, hgarb, heq⟩
  have hfun : r.kCoarse = garble r.kFine r.kGarb := by
    funext θ y
    exact heq θ y
  have his : IsGarblingOf r.kCoarse r.kFine := ⟨r.kGarb, hgarb, hfun⟩
  refine ⟨his, ?_⟩
  intro A _ _ u p
  exact monitoring_evsi_monotone u p his

/-! ### 7. Temporal bottleneck `N_e` AM-GM bound (`"bottleneck-ne-bound/1"`) -/

structure RawBottleneckNeBound where
  ploidy : ℕ
  neValues : List ℚ
  exactRetention : ℚ
  harmonicNe : ℚ
  harmonicRetentionPow : ℚ

def RawBottleneckNeBound.Accepts (r : RawBottleneckNeBound) : Prop :=
  1 ≤ r.ploidy ∧
  r.neValues ≠ [] ∧
  (∀ n ∈ r.neValues, (1 : ℚ) / (r.ploidy : ℚ) < n) ∧
  r.exactRetention = cumRetentionRat r.ploidy r.neValues ∧
  r.harmonicNe = harmonicNeRat r.neValues ∧
  r.harmonicRetentionPow = (1 - 1 / ((r.ploidy : ℚ) * r.harmonicNe)) ^ r.neValues.length

instance (r : RawBottleneckNeBound) : Decidable r.Accepts := by
  unfold RawBottleneckNeBound.Accepts; infer_instance

def checkBottleneckNeBound (r : RawBottleneckNeBound) : Bool := decide r.Accepts

/-- Soundness of `"bottleneck-ne-bound/1"`: if accepted, `exactRetention` and `harmonicNe`
match their exact rational formulas, `0 < exactRetention ≤ 1`, `0 < harmonicNe`, and
exact cumulative variance retention is bounded above by the harmonic-mean constant-`N_e`
retention `(1 - 1 / (ploidy * harmonicNe)) ^ T` (derived from `cumRetentionRat_le_harmonicNe_pow`,
proving `N_e^(T),exact ≤ N_e^(T),harmonic`). -/
theorem RawBottleneckNeBound.accepts_sound (r : RawBottleneckNeBound)
    (h : checkBottleneckNeBound r = true) :
    0 < r.exactRetention ∧
    r.exactRetention ≤ 1 ∧
    0 < r.harmonicNe ∧
    r.exactRetention = cumRetentionRat r.ploidy r.neValues ∧
    r.harmonicRetentionPow = (1 - 1 / ((r.ploidy : ℚ) * r.harmonicNe)) ^ r.neValues.length ∧
    r.exactRetention ≤ r.harmonicRetentionPow := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨hp, hne, hgt, hret, hharm, hpow⟩
  refine ⟨?_, ?_, ?_, hret, hpow, ?_⟩
  · rw [hret]; exact cumRetentionRat_pos hp hgt
  · rw [hret]; exact cumRetentionRat_le_one hp hgt
  · rw [hharm]; exact harmonicNeRat_pos hp hne hgt
  · rw [hret, hpow, hharm]
    exact cumRetentionRat_le_harmonicNe_pow hp hne hgt

/-! ### 8. Barber bipartite modularity null-model balance (`"bipartite-modularity-null/1"`) -/

structure RawBipartiteModularityNull where
  matrix : List (List ℚ)
  rowModules : List ℕ
  colModules : List ℕ
  totalWeight : ℚ
  modularity : ℚ

def RawBipartiteModularityNull.nRows (r : RawBipartiteModularityNull) : ℕ := r.matrix.length

def RawBipartiteModularityNull.nCols (r : RawBipartiteModularityNull) : ℕ :=
  match r.matrix with
  | [] => 0
  | row :: _ => row.length

def RawBipartiteModularityNull.mat (r : RawBipartiteModularityNull) :
    Fin r.nRows → Fin r.nCols → ℚ :=
  table r.matrix r.nRows r.nCols

def RawBipartiteModularityNull.rMod (r : RawBipartiteModularityNull) : Fin r.nRows → ℕ :=
  fun i => r.rowModules.getD i.val 0

def RawBipartiteModularityNull.cMod (r : RawBipartiteModularityNull) : Fin r.nCols → ℕ :=
  fun j => r.colModules.getD j.val 0

def RawBipartiteModularityNull.Accepts (r : RawBipartiteModularityNull) : Prop :=
  0 < r.nRows ∧
  0 < r.nCols ∧
  rect r.matrix r.nRows r.nCols = true ∧
  r.rowModules.length = r.nRows ∧
  r.colModules.length = r.nCols ∧
  (∀ i : Fin r.nRows, ∀ j : Fin r.nCols, 0 ≤ r.mat i j) ∧
  0 < CategoricalEcologyProofs.totalWeight r.mat ∧
  r.totalWeight = CategoricalEcologyProofs.totalWeight r.mat ∧
  r.modularity = barberModularity r.mat r.rMod r.cMod

instance (r : RawBipartiteModularityNull) : Decidable r.Accepts := by
  unfold RawBipartiteModularityNull.Accepts; infer_instance

def checkBipartiteModularityNull (r : RawBipartiteModularityNull) : Bool := decide r.Accepts

/-- Soundness of `"bipartite-modularity-null/1"`: if accepted, the Barber null-model matrix
has identically zero row sums, column sums, and total sum; assigning all row and column
species to a single module yields `Q_B = 0`; and the exact modularity satisfies
`-1 ≤ Q_B ≤ 1` (`|Q_B| ≤ 1`). -/
theorem RawBipartiteModularityNull.accepts_sound (r : RawBipartiteModularityNull)
    (h : checkBipartiteModularityNull r = true) :
    (∀ i : Fin r.nRows, ∑ j : Fin r.nCols, barberMatrix r.mat i j = 0) ∧
    (∀ j : Fin r.nCols, ∑ i : Fin r.nRows, barberMatrix r.mat i j = 0) ∧
    (∑ i : Fin r.nRows, ∑ j : Fin r.nCols, barberMatrix r.mat i j = 0) ∧
    (∀ g : ℕ, barberModularity r.mat (fun _ => g) (fun _ => g) = 0) ∧
    r.totalWeight = CategoricalEcologyProofs.totalWeight r.mat ∧
    r.modularity = barberModularity r.mat r.rMod r.cMod ∧
    (-1 ≤ r.modularity ∧ r.modularity ≤ 1) ∧
    |r.modularity| ≤ 1 := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨_, _, _, _, _, hnn, hm_pos, htw, hmod⟩
  have hm_ne : CategoricalEcologyProofs.totalWeight r.mat ≠ 0 := ne_of_gt hm_pos
  refine ⟨row_sum_barber_zero hm_ne,
          col_sum_barber_zero hm_ne,
          total_sum_barber_zero hm_ne,
          barberModularity_trivial_zero hm_ne,
          htw, hmod, ?_, ?_⟩
  · rw [hmod]; exact barberModularity_bounds hnn hm_pos r.rMod r.cMod
  · rw [hmod]; exact barberModularity_abs_le_one hnn hm_pos r.rMod r.cMod

/-! ### 9. Wave 7 provenance meet-semilattice & IVW pooling bound (`"provenance-pooling-bound/1"`) -/

structure RawProvenancePooling where
  grades : List EvidenceGrade
  compositeGrade : EvidenceGrade
  effects : List ℚ
  variances : List ℚ
  weights : List ℚ
  pooledMean : ℚ
  pooledVariance : ℚ

def RawProvenancePooling.k (r : RawProvenancePooling) : ℕ := r.effects.length

def RawProvenancePooling.y (r : RawProvenancePooling) : Fin r.k → ℚ := vec r.effects r.k
def RawProvenancePooling.v (r : RawProvenancePooling) : Fin r.k → ℚ := vec r.variances r.k
def RawProvenancePooling.w (r : RawProvenancePooling) : Fin r.k → ℚ := vec r.weights r.k

def RawProvenancePooling.Accepts (r : RawProvenancePooling) : Prop :=
  0 < r.k ∧
  r.variances.length = r.k ∧
  r.weights.length = r.k ∧
  (∀ i : Fin r.k, 0 < r.v i) ∧
  r.compositeGrade = meetGradeList r.grades ∧
  (∀ i : Fin r.k, r.w i = ivwWeight r.v i) ∧
  r.pooledMean = ivwPooledMean r.y r.v ∧
  r.pooledVariance = ivwPooledVar r.v

instance (r : RawProvenancePooling) : Decidable r.Accepts := by
  unfold RawProvenancePooling.Accepts; infer_instance

def checkProvenancePooling (r : RawProvenancePooling) : Bool := decide r.Accepts

/-- Soundness of `"provenance-pooling-bound/1"`: if accepted, the composite evidence grade
satisfies meet-semilattice downward monotonicity (`rank composite ≤ rank g` for every
constituent grade `g`) and `:knowledge_gap` absorption, while the inverse-variance pooling
weights are strictly positive and sum to `1`, the pooled mean lies within `[min_i y_i, max_i y_i]`,
and the pooled variance is strictly positive and contracts below every study variance `v_i`. -/
theorem RawProvenancePooling.accepts_sound (r : RawProvenancePooling)
    (h : checkProvenancePooling r = true) :
    (∀ g ∈ r.grades, r.compositeGrade.rank ≤ g.rank) ∧
    (.knowledgeGap ∈ r.grades → r.compositeGrade = .knowledgeGap) ∧
    (∀ i : Fin r.k, 0 < r.w i) ∧
    (∑ i : Fin r.k, r.w i = 1) ∧
    (∀ hne : (Finset.univ : Finset (Fin r.k)).Nonempty,
      Finset.univ.inf' hne r.y ≤ r.pooledMean ∧ r.pooledMean ≤ Finset.univ.sup' hne r.y) ∧
    (0 < r.pooledVariance ∧ ∀ i : Fin r.k, r.pooledVariance ≤ r.v i) := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨hk, _, _, hv, hcg, hw, hpm, hpv⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rw [hcg]
    exact meetGradeList_le_mem hg
  · intro hgap
    rw [hcg]
    exact meetGradeList_knowledgeGap_of_mem hgap
  · intro i
    rw [hw i]
    exact ivwWeight_pos hk hv i
  · calc
      ∑ i : Fin r.k, r.w i = ∑ i : Fin r.k, ivwWeight r.v i :=
        Finset.sum_congr rfl fun i _ => hw i
      _ = 1 := ivw_weights_sum_one hk hv
  · intro hne
    rw [hpm]
    exact ivw_pooled_between_min_max hne hv
  · rw [hpv]
    exact ⟨ivw_variance_pos hk hv, fun i => ivw_variance_le_each hv i⟩

/-! ### 10. Wave 8 conception-presheaf slippage & global sections (`"conception-slippage/1"`) -/

structure RawConceptionSlippage where
  scores : List (List ℚ)
  restrictions : List (ℕ × ℕ)
  optimalActions : List (List ℕ)
  globalSection : Option ℕ
  exactMaxSlippage : ℚ
  claimedMaxSlippage : ℚ

def RawConceptionSlippage.nConceptions (r : RawConceptionSlippage) : ℕ := r.scores.length

def RawConceptionSlippage.nActions (r : RawConceptionSlippage) : ℕ :=
  match r.scores with
  | [] => 0
  | row :: _ => row.length

def RawConceptionSlippage.U (r : RawConceptionSlippage) :
    Fin r.nConceptions → Fin r.nActions → ℚ :=
  table r.scores r.nConceptions r.nActions

def RawConceptionSlippage.Accepts (r : RawConceptionSlippage) : Prop :=
  0 < r.nConceptions ∧
  0 < r.nActions ∧
  rect r.scores r.nConceptions r.nActions = true ∧
  r.optimalActions.length = r.nConceptions ∧
  (∀ e ∈ r.restrictions, e.1 < r.nConceptions ∧ e.2 < r.nConceptions) ∧
  (∀ row ∈ r.optimalActions, ∀ a ∈ row, a < r.nActions) ∧
  (∀ c : Fin r.nConceptions, ∀ a : Fin r.nActions,
    a.val ∈ r.optimalActions.getD c.val [] ↔
      ∀ a' : Fin r.nActions, r.U c a' ≤ r.U c a) ∧
  (match r.globalSection with
    | some idx =>
      ∃ hlt : idx < r.nActions,
        ∀ c : Fin r.nConceptions, ∀ a' : Fin r.nActions, r.U c a' ≤ r.U c ⟨idx, hlt⟩
    | none =>
      ∀ a : Fin r.nActions,
        ¬ (∀ c : Fin r.nConceptions, ∀ a' : Fin r.nActions, r.U c a' ≤ r.U c a)) ∧
  (∀ e ∈ r.restrictions, ∀ hs : e.1 < r.nConceptions, ∀ hd : e.2 < r.nConceptions,
    ∀ a₁ : Fin r.nActions, (∀ b : Fin r.nActions, r.U ⟨e.1, hs⟩ b ≤ r.U ⟨e.1, hs⟩ a₁) →
      ∀ a₂ : Fin r.nActions, r.U ⟨e.2, hd⟩ a₂ - r.U ⟨e.2, hd⟩ a₁ ≤ r.exactMaxSlippage) ∧
  (if r.restrictions = [] then r.exactMaxSlippage = 0
   else ∃ e ∈ r.restrictions, ∃ hs : e.1 < r.nConceptions, ∃ hd : e.2 < r.nConceptions,
     ∃ a₁ : Fin r.nActions, (∀ b : Fin r.nActions, r.U ⟨e.1, hs⟩ b ≤ r.U ⟨e.1, hs⟩ a₁) ∧
       ∃ a₂ : Fin r.nActions, r.U ⟨e.2, hd⟩ a₂ - r.U ⟨e.2, hd⟩ a₁ = r.exactMaxSlippage) ∧
  r.exactMaxSlippage ≤ r.claimedMaxSlippage

instance (r : RawConceptionSlippage) : Decidable r.Accepts := by
  unfold RawConceptionSlippage.Accepts
  cases r.globalSection <;> infer_instance

def checkConceptionSlippage (r : RawConceptionSlippage) : Bool := decide r.Accepts

/-- Soundness of `"conception-slippage/1"`: if accepted, `exactMaxSlippage` is nonnegative
and bounded above by `claimedMaxSlippage`; every restriction pair `(s, d)` satisfies
`0 ≤ pairSlippage s d ≤ exactMaxSlippage` and `pairSlippage s d ≤ conceptionRange d`;
zero exact slippage implies optimal-subpresheaf inclusion `argmaxSet s ⊆ argmaxSet d` along
every restriction; `globalSection = some idx` certifies a genuine global section with zero
slippage into every conception and optimality under every convex combination of conceptions;
and `globalSection = none` certifies that no global section exists. -/
theorem RawConceptionSlippage.accepts_sound (r : RawConceptionSlippage)
    (h : checkConceptionSlippage r = true) :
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
      (r.globalSection = none → ∀ a : Fin r.nActions, ¬ IsGlobalSection r.U ha a) := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨hc, ha, _, _, hr_bnd, _, _, hgs, hub, hatt, hclaim⟩
  have hpair_le : ∀ (e : ℕ × ℕ), e ∈ r.restrictions →
      ∀ (hs : e.1 < r.nConceptions) (hd : e.2 < r.nConceptions),
        pairSlippage r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩ ≤ r.exactMaxSlippage := by
    intro e he hs hd
    unfold pairSlippage
    refine Finset.sup'_le _ _ fun a₁ ha₁ => ?_
    have hmax1 : ∀ b : Fin r.nActions, r.U ⟨e.1, hs⟩ b ≤ r.U ⟨e.1, hs⟩ a₁ := by
      intro b
      have hEq : r.U ⟨e.1, hs⟩ a₁ = conceptionMax r.U ha ⟨e.1, hs⟩ :=
        (Finset.mem_filter.mp ha₁).2
      have hsup : r.U ⟨e.1, hs⟩ b ≤ conceptionMax r.U ha ⟨e.1, hs⟩ :=
        Finset.le_sup' (r.U ⟨e.1, hs⟩) (Finset.mem_univ b)
      linarith
    unfold actionSlippage conceptionMax
    have hsup2 :
        Finset.univ.sup' (actionsNonempty ha) (r.U ⟨e.2, hd⟩) ≤
          r.exactMaxSlippage + r.U ⟨e.2, hd⟩ a₁ := by
      refine Finset.sup'_le _ _ fun a₂ _ => ?_
      have hdiff := hub e he hs hd a₁ hmax1 a₂
      linarith
    linarith
  have hnn : 0 ≤ r.exactMaxSlippage := by
    by_cases hnil : r.restrictions = []
    · simp only [hnil, ↓reduceIte] at hatt
      linarith
    · simp only [hnil, ↓reduceIte] at hatt
      rcases hatt with ⟨e, he, hs, hd, _, _, _, _⟩
      exact le_trans (slippage_nonneg r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩) (hpair_le e he hs hd)
  refine ⟨hc, ha, hnn, hclaim, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases hr_bnd e he with ⟨hs, hd⟩
    exact ⟨hs, hd,
      slippage_nonneg r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩,
      hpair_le e he hs hd,
      slippage_bounded_by_range r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩⟩
  · intro hzero e he hs hd
    have hle := hpair_le e he hs hd
    rw [hzero] at hle
    have hge := slippage_nonneg r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩
    exact (pairSlippage_eq_zero_iff_subset r.U ha ⟨e.1, hs⟩ ⟨e.2, hd⟩).mp (le_antisymm hle hge)
  · intro idx hsome
    rw [hsome] at hgs
    rcases hgs with ⟨hlt, hmax⟩
    have hsec : IsGlobalSection r.U ha ⟨idx, hlt⟩ :=
      (isGlobalSection_iff_forall_le r.U ha ⟨idx, hlt⟩).mpr hmax
    refine ⟨hlt, hsec,
      (global_section_iff_zero_slippage_all r.U ha ⟨idx, hlt⟩).mp hsec, ?_⟩
    intro w hw_nn hw_sum
    exact (convex_conception_preserves_global_section hsec hw_nn hw_sum).1
  · intro hnone a hsec
    rw [hnone] at hgs
    exact hgs a ((isGlobalSection_iff_forall_le r.U ha a).mp hsec)

/-! ### 11. Wave 9 Boolean-to-Petri correspondence (`"boolean-petri-correspondence/1"`) -/

/-- Little-endian bitmask encoding `∑_i (if b i then 2^i else 0)` of a Boolean state `b`. -/
def maskOfBits {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if b i then 2 ^ i.val else 0

/-- Little-endian Boolean state decoding `i ↦ Nat.testBit m i` of an integer mask `m`. -/
def bitsOfMask (n m : ℕ) : Fin n → Bool :=
  fun i => Nat.testBit m i.val

structure RawBooleanPetri where
  nVars : ℕ
  truthTables : List (List Bool)
  tau : List ℚ
  testState : List ℚ
  petriRhs : List ℚ
  boolecubeRhs : List ℚ
  fixedPoints : List ℕ

def RawBooleanPetri.B (r : RawBooleanPetri) (i : Fin r.nVars) (b : Fin r.nVars → Bool) : Bool :=
  (r.truthTables.getD i.val []).getD (maskOfBits b) false

def RawBooleanPetri.tauVec (r : RawBooleanPetri) : Fin r.nVars → ℚ :=
  vec r.tau r.nVars

def RawBooleanPetri.xVec (r : RawBooleanPetri) : Fin r.nVars → ℚ :=
  vec r.testState r.nVars

def RawBooleanPetri.petriRhsVec (r : RawBooleanPetri) : Fin r.nVars → ℚ :=
  vec r.petriRhs r.nVars

def RawBooleanPetri.boolecubeRhsVec (r : RawBooleanPetri) : Fin r.nVars → ℚ :=
  vec r.boolecubeRhs r.nVars

def RawBooleanPetri.Accepts (r : RawBooleanPetri) : Prop :=
  0 < r.nVars ∧
  r.truthTables.length = r.nVars ∧
  (∀ row ∈ r.truthTables, row.length = 2 ^ r.nVars) ∧
  r.tau.length = r.nVars ∧
  (∀ i : Fin r.nVars, 0 < r.tauVec i) ∧
  r.testState.length = r.nVars ∧
  (∀ i : Fin r.nVars, 0 ≤ r.xVec i ∧ r.xVec i ≤ 1) ∧
  r.petriRhs.length = r.nVars ∧
  r.boolecubeRhs.length = r.nVars ∧
  (∀ i : Fin r.nVars, r.petriRhsVec i = mintermMassActionRhs r.B r.tauVec r.xVec i) ∧
  (∀ i : Fin r.nVars, r.boolecubeRhsVec i = booleCubeRhs r.B r.tauVec r.xVec i) ∧
  (∀ i : Fin r.nVars, r.petriRhsVec i = r.boolecubeRhsVec i) ∧
  (∀ m ∈ r.fixedPoints, m < 2 ^ r.nVars ∧
    ∀ i : Fin r.nVars, r.B i (bitsOfMask r.nVars m) = bitsOfMask r.nVars m i) ∧
  (∀ b : Fin r.nVars → Bool,
    (maskOfBits b ∈ r.fixedPoints) ↔ (∀ i : Fin r.nVars, r.B i b = b i))

instance (r : RawBooleanPetri) : Decidable r.Accepts := by
  unfold RawBooleanPetri.Accepts
  infer_instance

def checkBooleanPetri (r : RawBooleanPetri) : Bool := decide r.Accepts

/-- Soundness of `"boolean-petri-correspondence/1"`: if accepted,
1. `0 < r.nVars`, every relaxation time `tau_i > 0`, and `testState ∈ [0, 1]^n`;
2. every complementary-place minterm transition of the induced Petri net preserves the
   exact P-invariant `m(j_off) + m(j_on)` across all markings and firing rates;
3. the exported `petri_rhs` and `boolecube_rhs` agree identically at `testState` AND the
   full Petri-arc mass-action ODE equals the canonical BooleCube ODE at EVERY rational state
   `x : Fin n → ℚ`;
4. `fixed_points` matches the exact Boolean fixed points `B(b) = b` across all `2^n`
   vertices, which coincide identically with the vertex equilibria of both `booleCubeRhs`
   and `petriMintermRhs`. -/
theorem RawBooleanPetri.accepts_sound (r : RawBooleanPetri)
    (h : checkBooleanPetri r = true) :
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
        (∀ i : Fin r.nVars, petriMintermRhs r.B r.tauVec (vertexRat b) i = 0))) := by
  have hA : r.Accepts := of_decide_eq_true h
  rcases hA with ⟨hn, _, _, _, htau, _, hx, _, _, hpr, hbc, heq, _, hfp⟩
  refine ⟨hn, htau, hx, ?_, ?_, ?_, ?_⟩
  · intro i j row m rate
    exact (petri_complementary_pinvariant i j row (r.B i row) m rate).2
  · intro i
    refine ⟨heq i, ?_, hbc i⟩
    rw [hpr i, mass_action_minterm_eq_boolecube, ← petri_mass_action_eq_boolecube]
  · intro x i
    exact petri_mass_action_eq_boolecube r.B r.tauVec x i
  · intro b
    refine ⟨hfp b, ?_, ?_⟩
    · constructor
      · intro hB i
        exact (boolecube_vertex_fixed_point_iff r.B r.tauVec htau b i).mp (hB i)
      · intro hz i
        exact (boolecube_vertex_fixed_point_iff r.B r.tauVec htau b i).mpr (hz i)
    · constructor
      · intro hB i
        rw [petri_mass_action_eq_boolecube]
        exact (boolecube_vertex_fixed_point_iff r.B r.tauVec htau b i).mp (hB i)
      · intro hz i
        have hzi := hz i
        rw [petri_mass_action_eq_boolecube] at hzi
        exact (boolecube_vertex_fixed_point_iff r.B r.tauVec htau b i).mpr hzi

end CategoricalEcologyProofs.Certificate
