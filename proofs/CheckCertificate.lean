/-
`lake exe check_certificate FILE.json`

Decides exact rational Wave 5 certificates exported by `CategoricalEcology.jl/src/certificates.jl`:
* `"vcg-certificate/1"`
* `"shapley-core-certificate/1"`
* `"faith-pd-submodularity-certificate/1"`
* `"mtt-monotonicity-certificate/1"`
* `"pooling-bayesianity-certificate/1"`
* `"blackwell-monitoring-certificate/1"`
* `"bottleneck-ne-bound/1"`
* `"bipartite-modularity-null/1"`
* `"provenance-pooling-bound/1"`
* `"conception-slippage/1"`
* `"boolean-petri-correspondence/1"`

Exit codes: 0 = accepted (proved soundness theorem applies), 1 = rejected, 2 = malformed JSON/schema.
-/
import CategoricalEcologyProofs.Certificate.Wave5Checkers
import Lean.Data.Json.Parser

open Lean CategoricalEcologyProofs CategoricalEcologyProofs.Certificate

def parseRat (s : String) : Except String ℚ :=
  match s.splitOn "/" with
  | [n] =>
    match n.toInt? with
    | some i => pure (i : ℚ)
    | none => throw s!"not a rational: {s.quote}"
  | [n, d] =>
    match n.toInt?, d.toNat? with
    | some i, some k =>
      if k = 0 then throw s!"zero denominator: {s.quote}" else pure ((i : ℚ) / (k : ℚ))
    | _, _ => throw s!"not a rational: {s.quote}"
  | _ => throw s!"not a rational: {s.quote}"

def ratOfJson : Json → Except String ℚ
  | .str s => parseRat s
  | .num n => if n.exponent = 0 then pure (n.mantissa : ℚ) else throw "numbers must be exact"
  | _ => throw "expected a rational as a string or integer"

def natOfJson (j : Json) : Except String ℕ := j.getNat?
def boolOfJson (j : Json) : Except String Bool := j.getBool?

def ratList (j : Json) : Except String (List ℚ) := do
  let arr ← j.getArr?
  arr.toList.mapM ratOfJson

def natList (j : Json) : Except String (List ℕ) := do
  let arr ← j.getArr?
  arr.toList.mapM natOfJson

def boolList (j : Json) : Except String (List Bool) := do
  let arr ← j.getArr?
  arr.toList.mapM boolOfJson

def ratMatrix (j : Json) : Except String (List (List ℚ)) := do
  let arr ← j.getArr?
  arr.toList.mapM ratList

def natListList (j : Json) : Except String (List (List ℕ)) := do
  let arr ← j.getArr?
  arr.toList.mapM natList

def boolListList (j : Json) : Except String (List (List Bool)) := do
  let arr ← j.getArr?
  arr.toList.mapM boolList

def parseEvidenceGrade (s : String) : Except String EvidenceGrade :=
  match s with
  | "knowledge_gap" => pure .knowledgeGap
  | "expert_elicitation" => pure .expertElicitation
  | "proxy_taxon" => pure .proxyTaxon
  | "meta_analysis" => pure .metaAnalysis
  | "empirical" => pure .empirical
  | _ => throw s!"unknown evidence grade: {s.quote}"

def gradeOfJson (j : Json) : Except String EvidenceGrade := do
  parseEvidenceGrade (← j.getStr?)

def gradeList (j : Json) : Except String (List EvidenceGrade) := do
  let arr ← j.getArr?
  arr.toList.mapM gradeOfJson

def optNatOfJson (j : Json) : Except String (Option ℕ) :=
  match j with
  | .null => pure none
  | _ => some <$> j.getNat?

def natPairOfJson (j : Json) : Except String (ℕ × ℕ) := do
  let arr ← j.getArr?
  match arr.toList with
  | [a, b] => pure (← natOfJson a, ← natOfJson b)
  | _ => throw "expected a 2-element [src, dst] restriction pair"

def natPairList (j : Json) : Except String (List (ℕ × ℕ)) := do
  let arr ← j.getArr?
  arr.toList.mapM natPairOfJson

def field (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"missing field {k.quote}"

def runVCG (j : Json) : IO UInt32 := do
  let parsed : Except String RawVCG := do
    pure {
      benefits := ← ratList (← field j "benefits")
      bids := ← ratList (← field j "bids")
      winners := ← boolList (← field j "winners")
      payments := ← ratList (← field j "payments")
      withoutIWelfare := ← ratList (← field j "without_i_welfare")
      totalWelfare := ← ratOfJson (← field j "total_welfare")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed vcg certificate: {e}"; return 2
  | .ok r =>
    let ok := checkVCG r
    IO.println s!"schema: vcg-certificate/1, bidders: {r.n}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runShapleyCore (j : Json) : IO UInt32 := do
  let parsed : Except String RawShapleyCore := do
    pure {
      nPlayers := ← natOfJson (← field j "n_players")
      values := ← ratList (← field j "values")
      shapley := ← ratList (← field j "shapley")
      inCore := ← boolOfJson (← field j "in_core")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed shapley-core certificate: {e}"; return 2
  | .ok r =>
    let ok := checkShapleyCore r
    IO.println s!"schema: shapley-core-certificate/1, players: {r.nPlayers}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runFaithPD (j : Json) : IO UInt32 := do
  let parsed : Except String RawFaithPD := do
    pure {
      edgeWeights := ← ratList (← field j "edge_weights")
      support := ← natListList (← field j "support")
      setA := ← natList (← field j "set_a")
      setB := ← natList (← field j "set_b")
      pdA := ← ratOfJson (← field j "pd_a")
      pdB := ← ratOfJson (← field j "pd_b")
      pdUnion := ← ratOfJson (← field j "pd_union")
      pdInter := ← ratOfJson (← field j "pd_inter")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed faith-pd certificate: {e}"; return 2
  | .ok r =>
    let ok := checkFaithPD r
    IO.println s!"schema: faith-pd-submodularity-certificate/1, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runMTT (j : Json) : IO UInt32 := do
  let parsed : Except String RawMTTMonotonicity := do
    pure {
      costBefore := ← ratMatrix (← field j "cost_before")
      costAfter := ← ratMatrix (← field j "cost_after")
      ignitions := ← natList (← field j "ignitions")
      arrivalBefore := ← ratList (← field j "arrival_before")
      arrivalAfter := ← ratList (← field j "arrival_after")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed mtt certificate: {e}"; return 2
  | .ok r =>
    let ok := checkMTTMonotonicity r
    IO.println s!"schema: mtt-monotonicity-certificate/1, cells: {r.n}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runPooling (j : Json) : IO UInt32 := do
  let parsed : Except String RawPoolingBayesianity := do
    pure {
      experts := ← ratMatrix (← field j "experts")
      exponents := ← natList (← field j "exponents")
      likelihood := ← ratList (← field j "likelihood")
      posterior := ← ratList (← field j "posterior")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed pooling certificate: {e}"; return 2
  | .ok r =>
    let ok := checkPoolingBayesianity r
    IO.println s!"schema: pooling-bayesianity-certificate/1, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runBlackwell (j : Json) : IO UInt32 := do
  let parsed : Except String RawBlackwellMonitoring := do
    pure {
      fine := ← ratMatrix (← field j "fine")
      coarse := ← ratMatrix (← field j "coarse")
      garbling := ← ratMatrix (← field j "garbling")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed blackwell certificate: {e}"; return 2
  | .ok r =>
    let ok := checkBlackwellMonitoring r
    IO.println s!"schema: blackwell-monitoring-certificate/1, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runBottleneckNeBound (j : Json) : IO UInt32 := do
  let parsed : Except String RawBottleneckNeBound := do
    pure {
      ploidy := ← natOfJson (← field j "ploidy")
      neValues := ← ratList (← field j "ne_values")
      exactRetention := ← ratOfJson (← field j "exact_retention")
      harmonicNe := ← ratOfJson (← field j "harmonic_ne")
      harmonicRetentionPow := ← ratOfJson (← field j "harmonic_retention_pow")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed bottleneck-ne-bound certificate: {e}"; return 2
  | .ok r =>
    let ok := checkBottleneckNeBound r
    IO.println s!"schema: bottleneck-ne-bound/1, generations: {r.neValues.length}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runBipartiteModularityNull (j : Json) : IO UInt32 := do
  let parsed : Except String RawBipartiteModularityNull := do
    pure {
      matrix := ← ratMatrix (← field j "matrix")
      rowModules := ← natList (← field j "row_modules")
      colModules := ← natList (← field j "col_modules")
      totalWeight := ← ratOfJson (← field j "total_weight")
      modularity := ← ratOfJson (← field j "modularity")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed bipartite-modularity-null certificate: {e}"; return 2
  | .ok r =>
    let ok := checkBipartiteModularityNull r
    IO.println s!"schema: bipartite-modularity-null/1, shape: {r.nRows}x{r.nCols}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runProvenancePooling (j : Json) : IO UInt32 := do
  let parsed : Except String RawProvenancePooling := do
    pure {
      grades := ← gradeList (← field j "grades")
      compositeGrade := ← gradeOfJson (← field j "composite_grade")
      effects := ← ratList (← field j "effects")
      variances := ← ratList (← field j "variances")
      weights := ← ratList (← field j "weights")
      pooledMean := ← ratOfJson (← field j "pooled_mean")
      pooledVariance := ← ratOfJson (← field j "pooled_variance")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed provenance-pooling-bound certificate: {e}"; return 2
  | .ok r =>
    let ok := checkProvenancePooling r
    IO.println s!"schema: provenance-pooling-bound/1, studies: {r.k}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runConceptionSlippage (j : Json) : IO UInt32 := do
  let parsed : Except String RawConceptionSlippage := do
    pure {
      scores := ← ratMatrix (← field j "scores")
      restrictions := ← natPairList (← field j "restrictions")
      optimalActions := ← natListList (← field j "optimal_actions")
      globalSection := ← optNatOfJson (← field j "global_section")
      exactMaxSlippage := ← ratOfJson (← field j "exact_max_slippage")
      claimedMaxSlippage := ← ratOfJson (← field j "claimed_max_slippage")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed conception-slippage certificate: {e}"; return 2
  | .ok r =>
    let ok := checkConceptionSlippage r
    IO.println s!"schema: conception-slippage/1, conceptions: {r.nConceptions}, actions: {r.nActions}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def runBooleanPetri (j : Json) : IO UInt32 := do
  let parsed : Except String RawBooleanPetri := do
    pure {
      nVars := ← natOfJson (← field j "n_vars")
      truthTables := ← boolListList (← field j "truth_tables")
      tau := ← ratList (← field j "tau")
      testState := ← ratList (← field j "test_state")
      petriRhs := ← ratList (← field j "petri_rhs")
      boolecubeRhs := ← ratList (← field j "boolecube_rhs")
      fixedPoints := ← natList (← field j "fixed_points")
    }
  match parsed with
  | .error e => IO.eprintln s!"malformed boolean-petri-correspondence certificate: {e}"; return 2
  | .ok r =>
    let ok := checkBooleanPetri r
    IO.println s!"schema: boolean-petri-correspondence/1, vars: {r.nVars}, fixed_points: {r.fixedPoints.length}, accepted: {if ok then "yes" else "no"}"
    return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match ← (IO.FS.readFile path).toBaseIO with
    | .error e => IO.eprintln s!"cannot read {path}: {e}"; return 2
    | .ok text =>
      match Json.parse text with
      | .error e => IO.eprintln s!"not JSON: {e}"; return 2
      | .ok j =>
        match (field j "schema").bind fun s => s.getStr? with
        | .ok "vcg-certificate/1" => runVCG j
        | .ok "shapley-core-certificate/1" => runShapleyCore j
        | .ok "faith-pd-submodularity-certificate/1" => runFaithPD j
        | .ok "mtt-monotonicity-certificate/1" => runMTT j
        | .ok "pooling-bayesianity-certificate/1" => runPooling j
        | .ok "blackwell-monitoring-certificate/1" => runBlackwell j
        | .ok "bottleneck-ne-bound/1" => runBottleneckNeBound j
        | .ok "bipartite-modularity-null/1" => runBipartiteModularityNull j
        | .ok "provenance-pooling-bound/1" => runProvenancePooling j
        | .ok "conception-slippage/1" => runConceptionSlippage j
        | .ok "boolean-petri-correspondence/1" => runBooleanPetri j
        | .ok s => IO.eprintln s!"unknown schema {s.quote}"; return 2
        | .error e => IO.eprintln s!"malformed document: {e}"; return 2
  | _ =>
    IO.eprintln "usage: check_certificate FILE.json"
    return 2
