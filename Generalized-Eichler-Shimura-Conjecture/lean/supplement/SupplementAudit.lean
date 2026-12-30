import ESLocalDegreeOne
import ESGlobalOfLocal
import RosatiTypeCheck01
import ESFromGlnStatements

/-! Export an inventory for the four supplementary modules. -/
open Lean
set_option maxHeartbeats 0
private def monitored : Array Name := #[`ESLocalDegreeOne, `ESGlobalOfLocal, `RosatiTypeCheck01, `ESFromGlnStatements]

run_cmd do
  let env ← getEnv
  let mut files : Nat := 0
  let mut seen : Nat := 0
  let mut thms : Nat := 0
  let mut inherited : Nat := 0
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless monitored.contains m do continue
    files := files + 1
    let mut nthm : Nat := 0
    let mut inh : Nat := 0
    for ci in data.constants do
      let n := ci.name
      if ci.isAxiom then throwError "Local assumption {n}"
      let body := ((ci.value? true).map Expr.getUsedConstants).getD #[]
      if body.contains ``sorryAx || ci.type.getUsedConstants.contains ``sorryAx then
        throwError "Local placeholder {n}"
      if ci.isTheorem then
        let axioms ← Lean.collectAxioms n
        for ax in axioms do
          unless #[``propext,``Classical.choice,``Quot.sound,``sorryAx].contains ax do
            throwError "Unexpected dependency {n}: {ax}"
        nthm := nthm + 1
        if axioms.contains ``sorryAx then inh := inh + 1
    seen := seen + data.constants.size
    thms := thms + nthm
    inherited := inherited + inh
    logInfo m!"MODULE {m} {data.constants.size} {nthm} {inh}"
  unless files == monitored.size do throwError "Missing module {files} of {monitored.size}"
  logInfo m!"TOTAL {files} {seen} {thms} {inherited}"
