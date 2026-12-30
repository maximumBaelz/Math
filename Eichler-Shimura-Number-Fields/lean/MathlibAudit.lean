import Algebra
import ESArithmeticFrobenius
import ESBianchi
import ESBrauer
import ESBrauerSymbol
import ESClassField
import ESClosure
import ESComparison
import ESCyclic
import ESCyclicBridge
import ESCyclicField
import ESCyclotomic
import ESFibre
import ESFieldDescent
import ESFrobenius
import ESGeometry
import ESGroupImage
import ESInertiaQuotient
import ESLocalField
import ESLocalSplit
import ESLocalTheorem
import ESPrimeTransport
import ESProfiniteFrob
import ESRamified
import ESRealCyclotomic
import ESRealizationA
import ESReversing
import ESRosati
import ESTaylor
import ESWild02
import ESWildRamification
import LieAlgebraE
import LieTensorB
import Project03
import QBlock02
import QCSA01
import QExtend01

/-! Check the actual imported declarations, including the generated auxiliary proofs.
    Only modules built against Mathlib alone are included in this check. -/
open Lean
set_option maxHeartbeats 0

private def monitored : Array Name := #[`Algebra, `ESArithmeticFrobenius, `ESBianchi, `ESBrauer, `ESBrauerSymbol, `ESClassField, `ESClosure, `ESComparison, `ESCyclic, `ESCyclicBridge, `ESCyclicField, `ESCyclotomic, `ESFibre, `ESFieldDescent, `ESFrobenius, `ESGeometry, `ESGroupImage, `ESInertiaQuotient, `ESLocalField, `ESLocalSplit, `ESLocalTheorem, `ESPrimeTransport, `ESProfiniteFrob, `ESRamified, `ESRealCyclotomic, `ESRealizationA, `ESReversing, `ESRosati, `ESTaylor, `ESWild02, `ESWildRamification, `LieAlgebraE, `LieTensorB, `Project03, `QBlock02, `QCSA01, `QExtend01]

private partial def traceDeps (env : Environment) (todo : List Name)
    (visited holes : NameSet) : NameSet := Id.run do
  let c :: rest := todo | return holes
  if visited.contains c then return traceDeps env rest visited holes
  let visited := visited.insert c
  if let some i := env.getModuleIdxFor? c then
    let modName := env.header.moduleNames[i.toNat]!
    if modName != `Challenge && !monitored.contains modName then
      return traceDeps env rest visited holes
  let some ci := env.find? c | return traceDeps env rest visited holes
  let deps := ci.type.getUsedConstants ++
    ((ci.value? true).map Expr.getUsedConstants).getD #[]
  let holes := if deps.contains ``sorryAx then holes.insert c else holes
  return traceDeps env (deps.toList ++ rest) visited holes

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
  if inherited != 0 then throwError "Unresolved dependencies: {inherited}"
  logInfo m!"TOTAL {files} {seen} {thms} {inherited}"
  for n in #[``NumberFieldES.Block.Fibre.theorem3, ``NumberFieldES.Block.Fibre.inertia_obstruction, ``NumberFieldES.Block.Fibre.frobenius_obstruction, ``NumberFieldES.Block.Fibre.ramified_non_split_forall, ``NumberFieldES.Block.Realization.fibre, ``NumberFieldES.GoodReduction.InertiaData.corollary5_of_fibres, ``NumberFieldES.GoodReduction.InertiaData.rational_of_fibres, ``NumberFieldES.BianchiLevel.bianchi_level, ``NumberFieldES.Brauer.ClassFieldInput.localTheory, ``NumberFieldES.Rosati.Polarization.det_eq_cyclotomic] do
    let some th := env.find? n | throwError "Unknown theorem {n}"
    let ty := traceDeps env th.type.getUsedConstants.toList {} {}
    let all := traceDeps env [n] {} {}
    for q in all.toList do
      let some i := env.getModuleIdxFor? q | throwError "Unattributed carrier {q}"
      unless env.header.moduleNames[i.toNat]! == `Challenge do throwError "Local carrier {q}"
    let extra := all.toList.filter fun d => !ty.contains d
    let axs ← Lean.collectAxioms n
    logInfo m!"DEPENDENCIES {n} {ty.toList.length} {all.toList.length} {extra.length} {axs}"
