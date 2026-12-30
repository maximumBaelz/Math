import Algebra
import Def03
import Def05
import ESAllPrimeInertia
import ESApproxFrob
import ESArithmeticFrobenius
import ESBianchi
import ESBlock
import ESBrauer
import ESBrauerSymbol
import ESClassField
import ESClosure
import ESComparison
import ESCSASpanB
import ESCyclic
import ESCyclicBridge
import ESCyclicField
import ESCyclotomic
import ESDefiniteForm
import ESEulerOps
import ESExplicitLocal
import ESExteriorNewtonA
import ESExteriorOps
import ESFibre
import ESFieldDescent
import ESFiniteStructure
import ESFrobenius
import ESFrobeniusDescent
import ESFrobIntersection
import ESGeometry
import ESGroupImage
import ESHasseFinite
import ESHasseGln
import ESHenselNorm
import ESHenselPairsC
import ESInertiaCyclic
import ESInertiaExtension
import ESInertiaQuotient
import ESInertiaRationalOrder
import ESIntDiscB
import ESLocalField
import ESLocalNormC
import ESLocalSplit
import ESLocalTheorem
import ESNewton
import ESNormIndex
import ESNormPair
import ESOddCentre
import ESOddLocal
import ESOrbitFixed
import ESOrbitTrace
import ESPowerExtension
import ESPrimeTransport
import ESProcyclicSplit
import ESProfiniteFrob
import ESQuotientBlock
import ESRamified
import ESRankTwo
import ESRationalSymbols
import ESRealCyclotomic
import ESRealizationA
import ESReversing
import ESRootDescentB
import ESRootPeriod
import ESRosati
import ESTameCharacter
import ESTateCut
import ESTateSplitB
import ESTaylor
import ESWangBasic
import ESWangResidue
import ESWild02
import ESWildRamification
import Gauss01
import GWComplete
import GWCyclic
import GWExample
import GWRootsB
import GWTwo
import LieAlgebraE
import LieTensorB
import Project03
import QBlock02
import QCSA01
import QExtend01
import RatC02
import Thue01
import WildDirect01

/-! Check the actual imported declarations, including the generated auxiliary proofs.
    Statement-mode declarations from the upstream module are counted separately. -/
open Lean
set_option maxHeartbeats 0

private def monitored : Array Name := #[`Algebra, `Def03, `Def05, `ESAllPrimeInertia, `ESApproxFrob, `ESArithmeticFrobenius, `ESBianchi, `ESBlock, `ESBrauer, `ESBrauerSymbol, `ESClassField, `ESClosure, `ESComparison, `ESCSASpanB, `ESCyclic, `ESCyclicBridge, `ESCyclicField, `ESCyclotomic, `ESDefiniteForm, `ESEulerOps, `ESExplicitLocal, `ESExteriorNewtonA, `ESExteriorOps, `ESFibre, `ESFieldDescent, `ESFiniteStructure, `ESFrobenius, `ESFrobeniusDescent, `ESFrobIntersection, `ESGeometry, `ESGroupImage, `ESHasseFinite, `ESHasseGln, `ESHenselNorm, `ESHenselPairsC, `ESInertiaCyclic, `ESInertiaExtension, `ESInertiaQuotient, `ESInertiaRationalOrder, `ESIntDiscB, `ESLocalField, `ESLocalNormC, `ESLocalSplit, `ESLocalTheorem, `ESNewton, `ESNormIndex, `ESNormPair, `ESOddCentre, `ESOddLocal, `ESOrbitFixed, `ESOrbitTrace, `ESPowerExtension, `ESPrimeTransport, `ESProcyclicSplit, `ESProfiniteFrob, `ESQuotientBlock, `ESRamified, `ESRankTwo, `ESRationalSymbols, `ESRealCyclotomic, `ESRealizationA, `ESReversing, `ESRootDescentB, `ESRootPeriod, `ESRosati, `ESTameCharacter, `ESTateCut, `ESTateSplitB, `ESTaylor, `ESWangBasic, `ESWangResidue, `ESWild02, `ESWildRamification, `Gauss01, `GWComplete, `GWCyclic, `GWExample, `GWRootsB, `GWTwo, `LieAlgebraE, `LieTensorB, `Project03, `QBlock02, `QCSA01, `QExtend01, `RatC02, `Thue01, `WildDirect01]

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
  for n in #[``GW.defect_not_global, ``GW.local_to_global, ``GW.two_part_strong, ``NumberFieldES.Block.Fibre.theorem3, ``NumberFieldES.Block.Fibre.theorem3_explicit, ``NumberFieldES.Block.Fibre.theorem3_odd, ``NumberFieldES.Block.Fibre.wild_three_mod_four, ``NumberFieldES.GoodReduction.InertiaData.corollary5_of_fibres, ``NumberFieldES.GoodReduction.InertiaData.rational_of_fibres, ``NumberFieldES.Linear.trace_constraint, ``NumberFieldES.PhiDescent.rank_of_semilinear, ``NumberFieldES.Taylor.ExteriorOps.newton, ``NumberFieldES.Wang.descent, ``NumberFieldES.Wang.descent_of_fixed_roots, ``NumberFieldES.Definite.Block.unipotent_eq_one, ``NumberFieldES.Definite.RealData.central, ``NumberFieldES.Definite.central_of_positive, ``NumberFieldES.GoodReduction.approx_frob, ``NumberFieldES.Definite.mk_block, ``NumberFieldES.csa_span, ``NumberFieldES.Definite.extend_form, ``NumberFieldES.Hasse.over_padic, ``NumberFieldES.GoodReduction.powers_disjoint, ``NumberFieldES.Hasse.GlnCheck.from_statement, ``NumberFieldES.Hasse.finite_ramification, ``NumberFieldES.ResidueNorm.hensel_repr, ``NumberFieldES.GoodReduction.cyclic_on_block, ``NumberFieldES.GoodReduction.inertia_extension, ``NumberFieldES.GoodReduction.primitive_on_block, ``NumberFieldES.GoodReduction.rational_orders_on_block, ``NumberFieldES.GoodReduction.card_dvd_twelve_on_block, ``NumberFieldES.ResidueNorm.via_local, ``NumberFieldES.TateAction.norm_away, ``NumberFieldES.procyclic_split, ``NumberFieldES.GoodReduction.quotient_on_block, ``NumberFieldES.GoodReduction.residue_detector] do
    let some th := env.find? n | throwError "Unknown theorem {n}"
    let ty := traceDeps env th.type.getUsedConstants.toList {} {}
    let all := traceDeps env [n] {} {}
    for q in all.toList do
      let some i := env.getModuleIdxFor? q | throwError "Unattributed carrier {q}"
      unless env.header.moduleNames[i.toNat]! == `Challenge do throwError "Local carrier {q}"
    let extra := all.toList.filter fun d => !ty.contains d
    let axs ← Lean.collectAxioms n
    logInfo m!"DEPENDENCIES {n} {ty.toList.length} {all.toList.length} {extra.length} {axs}"
