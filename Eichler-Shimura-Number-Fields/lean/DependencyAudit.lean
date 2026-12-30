import Algebra
import ArbitraryES
import ESArithmeticFrobenius
import ESArtinWeight
import ESBadConductor
import ESBadEuler
import ESBadPlace
import ESBianchi
import ESBrauer
import ESBrauerSymbol
import ESCC02
import ESCheb01
import ESClassField
import ESClosure
import ESComparison
import ESConductorIdeal
import ESConductorSupport
import ESCyclic
import ESCyclicBridge
import ESCyclicField
import ESCyclotomic
import ESDeter04
import ESExact
import ESFibre
import ESFieldDescent
import ESFormTame
import ESFrobenius
import ESFrobeniusGln
import ESGeometry
import ESGlobalA
import ESGroupImage
import ESInertialTrace
import ESInertiaQuotient
import ESInputs02
import ESLocalField
import ESLocalSplit
import ESLocalTheorem
import ESMain
import ESMatrixInertia
import ESNewvectors
import ESParameterBridge
import ESParity02
import ESPointCount
import ESPositiveConductor
import ESPotentialTate
import ESPrimeTransport
import ESProfiniteFrob
import ESRamified
import ESReal02
import ESRealCyclotomic
import ESRealizationA
import ESReciprocal
import ESRestriction
import ESResults
import ESReversing
import ESRosati
import ESSimple
import ESSmooth
import ESStage
import ESTameBlock
import ESTameTwo
import ESTaylor
import ESTaylorArithmetic
import ESTaylorFinal
import ESUntwist
import ESWild02
import ESWildRamification
import Global01
import Global08
import IntegralStageB
import LieActionB
import LieAlgebraE
import LieCentreB
import LieCocharA
import LieConstructC
import LieDownA
import LieEntriesA
import LieFactorB
import LieGeneralB
import LieIntegralA
import LieJetsA
import LieLiftD
import LieMatricesB
import LieMatrixClearA
import LieModelB
import LieOrderB
import LiePowerC
import LieRationalC
import LieSplitB
import LieTensorB
import Power02
import Project03
import QBlock02
import QCSA01
import QExtend01
import TaylorCohomology
import WDRead02
import Weil05

/-! Check the actual imported declarations, including the generated auxiliary proofs.
    Statement-mode declarations from the upstream module are counted separately. -/
open Lean
set_option maxHeartbeats 0

private def monitored : Array Name := #[`Algebra, `ArbitraryES, `ESArithmeticFrobenius, `ESArtinWeight, `ESBadConductor, `ESBadEuler, `ESBadPlace, `ESBianchi, `ESBrauer, `ESBrauerSymbol, `ESCC02, `ESCheb01, `ESClassField, `ESClosure, `ESComparison, `ESConductorIdeal, `ESConductorSupport, `ESCyclic, `ESCyclicBridge, `ESCyclicField, `ESCyclotomic, `ESDeter04, `ESExact, `ESFibre, `ESFieldDescent, `ESFormTame, `ESFrobenius, `ESFrobeniusGln, `ESGeometry, `ESGlobalA, `ESGroupImage, `ESInertialTrace, `ESInertiaQuotient, `ESInputs02, `ESLocalField, `ESLocalSplit, `ESLocalTheorem, `ESMain, `ESMatrixInertia, `ESNewvectors, `ESParameterBridge, `ESParity02, `ESPointCount, `ESPositiveConductor, `ESPotentialTate, `ESPrimeTransport, `ESProfiniteFrob, `ESRamified, `ESReal02, `ESRealCyclotomic, `ESRealizationA, `ESReciprocal, `ESRestriction, `ESResults, `ESReversing, `ESRosati, `ESSimple, `ESSmooth, `ESStage, `ESTameBlock, `ESTameTwo, `ESTaylor, `ESTaylorArithmetic, `ESTaylorFinal, `ESUntwist, `ESWild02, `ESWildRamification, `Global01, `Global08, `IntegralStageB, `LieActionB, `LieAlgebraE, `LieCentreB, `LieCocharA, `LieConstructC, `LieDownA, `LieEntriesA, `LieFactorB, `LieGeneralB, `LieIntegralA, `LieJetsA, `LieLiftD, `LieMatricesB, `LieMatrixClearA, `LieModelB, `LieOrderB, `LiePowerC, `LieRationalC, `LieSplitB, `LieTensorB, `Power02, `Project03, `QBlock02, `QCSA01, `QExtend01, `TaylorCohomology, `WDRead02, `Weil05]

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
  if !(env.header.moduleNames.contains `Challenge) && inherited != 0 then
    throwError "Unresolved dependencies outside statement mode: {inherited}"
  logInfo m!"TOTAL {files} {seen} {thms} {inherited}"
  for n in #[``NumberFieldES.arbitrary_field, ``NumberFieldES.from_gln, ``NumberFieldES.Lie.exists_model, ``NumberFieldES.Lie.split_factor, ``NumberFieldES.Block.Fibre.theorem3, ``NumberFieldES.local_alternatives, ``NumberFieldES.Conductor.even_at, ``NumberFieldES.GoodReduction.GeometricPlace.bad_inverse_one, ``NumberFieldES.GoodReduction.InertiaData.corollary5_of_fibres, ``NumberFieldES.Taylor.taylor_arithmetic, ``NumberFieldES.Rosati.Polarization.det_eq_cyclotomic, ``NumberFieldES.theorem_one_algebra, ``NumberFieldES.arithmetic, ``NumberFieldES.monodromy, ``NumberFieldES.finite_places, ``NumberFieldES.theorem_one, ``NumberFieldES.eichler_shimura, ``NumberFieldES.CommonModel.specialize, ``NumberFieldES.ExternalGeometry.apply, ``NumberFieldES.Block.Realization.fibre, ``NumberFieldES.Taylor.corollary_seven, ``NumberFieldES.Taylor.Matches.arithmetic_data, ``NumberFieldES.Taylor.powers, ``NumberFieldES.Conductor.potential_bad, ``NumberFieldES.Conductor.index_two_bad, ``NumberFieldES.Conductor.index_one_of_exceptional_exponent, ``NumberFieldES.Conductor.index_two_large_prime, ``NumberFieldES.Conductor.positive_two, ``NumberFieldES.Conductor.ExactIdeal.variety_eq_power, ``NumberFieldES.Lie.Power.comparison, ``NumberFieldES.Lie.Power.model, ``NumberFieldES.GoodReduction.GeometricPlace.parameter_of_attached, ``NumberFieldES.GoodReduction.GeometricPlace.bad_place_from_block, ``NumberFieldES.BianchiLevel.bianchi_level, ``NumberFieldES.Potential.constituent_inertia, ``NumberFieldES.lift_all, ``NumberFieldES.TaylorFactor.pointCount, ``NumberFieldES.Brauer.ClassFieldInput.localTheory, ``ESDeter.finite_chebotarev, ``NumberFieldES.Block.Fibre.inertia_obstruction, ``NumberFieldES.Block.Fibre.frobenius_obstruction, ``NumberFieldES.Block.Fibre.ramified_non_split_forall, ``NumberFieldES.GoodReduction.InertiaData.rational_of_fibres, ``NumberFieldES.number_field, ``NumberFieldES.with_geometry, ``NumberFieldES.with_real_place, ``NumberFieldES.potentially_good, ``NumberFieldES.Taylor.realize, ``NumberFieldES.Taylor.taylor_cusp, ``NumberFieldES.Conductor.ExactIdeal.good_iff, ``NumberFieldES.Conductor.ExactIdeal.bad_iff_dvd, ``NumberFieldES.Conductor.good_iff_sph, ``NumberFieldES.full_spherical, ``NumberFieldES.fixed_reciprocal, ``NumberFieldES.ArithmeticData.result, ``NumberFieldES.exact_arithmetic, ``NumberFieldES.real_place] do
    let some th := env.find? n | throwError "Unknown theorem {n}"
    let ty := traceDeps env th.type.getUsedConstants.toList {} {}
    let all := traceDeps env [n] {} {}
    for q in all.toList do
      let some i := env.getModuleIdxFor? q | throwError "Unattributed carrier {q}"
      unless env.header.moduleNames[i.toNat]! == `Challenge do throwError "Local carrier {q}"
      if n == ``NumberFieldES.with_geometry || n == ``NumberFieldES.number_field ||
          n == ``NumberFieldES.with_real_place || n == ``NumberFieldES.Taylor.corollary_seven then
        logInfo m!"CARRIER {n} {if ty.contains q then "type" else "proof"} {q}"
    let extra := all.toList.filter fun d => !ty.contains d
    let axs ← Lean.collectAxioms n
    logInfo m!"DEPENDENCIES {n} {ty.toList.length} {all.toList.length} {extra.length} {axs}"
