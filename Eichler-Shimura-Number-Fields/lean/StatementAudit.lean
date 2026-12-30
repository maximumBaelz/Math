import ArbitraryES

/- For the pinned public statement only. This diagnostic is no substitute for
   checking the upstream proof module. -/

open Lean in
/-- Test which declarations with direct placeholder dependencies are reachable
from the theorem's type and its body. Skip imported Mathlib and Lean modules. -/
private partial def scan (env : Environment) (todo : List Name)
    (visited holes : NameSet) : NameSet := Id.run do
  let c :: rest := todo | return holes
  if visited.contains c then return scan env rest visited holes
  let visited := visited.insert c
  if let some i := env.getModuleIdxFor? c then
    let modName := env.header.moduleNames[i.toNat]!
    if modName != `Challenge && modName != `ArbitraryES then
      return scan env rest visited holes
  let some ci := env.find? c | return scan env rest visited holes
  let deps := ci.type.getUsedConstants ++
    ((ci.value? true).map Expr.getUsedConstants).getD #[]
  let holes := if deps.contains ``sorryAx then holes.insert c else holes
  return scan env (deps.toList ++ rest) visited holes

open Lean in
run_cmd do
  let env ← getEnv
  let some th := env.find? ``NumberFieldES.arbitrary_field | throwError "unknown theorem"
  let tyHoles := scan env th.type.getUsedConstants.toList {} {}
  let whole := scan env [th.name] {} {}
  let extra := whole.toList.filter fun n => !tyHoles.contains n
  logInfo m!"direct placeholder carriers via type: {tyHoles.toList.length}, via type and proof: {whole.toList.length}"
  logInfo m!"additional carriers: {extra.take 20}"
  logInfo m!"inherited declarations: {tyHoles.toList}"
  for n in whole.toList do
    let some i := env.getModuleIdxFor? n | throwError "local placeholder {n}"
    if env.header.moduleNames[i.toNat]! != `Challenge then throwError "non-challenge placeholder {n}"
  if !extra.isEmpty then throwError "extra dependencies in the deduction"

