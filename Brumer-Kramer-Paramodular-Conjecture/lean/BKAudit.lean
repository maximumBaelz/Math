import BKArithmetic
import Lean

/-! Trace references to the placeholder axiom through the project and Challenge.
The standard libraries are treated as dependencies. This supplements, and does
not replace, the kernel's #print axioms output. -/
open Lean

private partial def traceDeps (env : Environment) (todo : List Name)
    (visited holes : NameSet) : NameSet := Id.run do
  let c :: rest := todo | return holes
  if visited.contains c then return traceDeps env rest visited holes
  let visited := visited.insert c
  if let some i := env.getModuleIdxFor? c then
    let modName := env.header.moduleNames[i.toNat]!
    if modName.getRoot == `Mathlib || modName.getRoot == `Init || modName.getRoot == `Lean ||
        modName.getRoot == `Batteries || modName.getRoot == `Std then
      return traceDeps env rest visited holes
  let some ci := env.find? c | return traceDeps env rest visited holes
  let deps := ci.type.getUsedConstants ++
    ((ci.value? true).map Expr.getUsedConstants).getD #[]
  let holes := if deps.contains ``sorryAx then holes.insert c else holes
  return traceDeps env (deps.toList ++ rest) visited holes

run_cmd do
  let env ← getEnv
  for n in #[``BKRank.forward, ``BKRank.trace_test, ``BKRank.reverse_rank, ``BKRank.at_all_places, ``BKRank.rank_four, ``BKRank.inverse_satake, ``BKRank.from_gln, ``BKRank.reverse_from_gln,
      ``BKRank.balanced, ``BKRank.family_of_type_four, ``BKRank.family_of_belongs,
      ``BKRank.reverse_complete, ``BrumerKramer.tate_dual_sign,
      ``BrumerKramer.exterior_iff_of_lifts, ``BrumerKramer.exterior_iff_of_belongs,
      ``BrumerKramer.exterior_iff, ``BKRank.with_exterior, ``BKRank.from_form,
      ``BKRank.from_variety] do
    let some th := env.find? n | throwError "Unknown theorem {n}"
    let ty := traceDeps env th.type.getUsedConstants.toList {} {}
    let all := traceDeps env [n] {} {}
    for q in all.toList do
      let some i := env.getModuleIdxFor? q | throwError "Unattributed carrier {q}"
      unless env.header.moduleNames[i.toNat]! == `Challenge do throwError "Local carrier {q}"
    let extra := all.toList.filter fun d => !ty.contains d
    logInfo m!"{n} | Challenge declarations with placeholders in type closure {ty.toList.length} | additional in body closure {extra.length}"
