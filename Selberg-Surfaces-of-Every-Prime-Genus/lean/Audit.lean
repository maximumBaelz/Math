import ABridge
import AOrder
import AOrderAlgebra
import AOrderColours
import AOrderCompact
import AOrderConic
import AOrderDeterminant
import AOrderDiscrete
import AOrderExistence
import AOrderHilbert
import AOrderIntegral
import AOrderLocal
import AOrderMaximal
import AOrderOdd
import AOrderPacking
import AOrderPrimitive
import AOrderRamified
import AOrderReal
import AOrderSplitting
import AOrderTrace
import AOrderUnits
import Area
import AtCusps
import Atlas
import AtlasDisk
import AtlasEquivariance
import AtlasFilling
import Barrier
import ClosedBounds
import Commuting
import CommutingBase
import CommutingSums
import Comparison
import Completion
import Consequences
import Convergence
import Coordinates
import Curvature
import CurvatureLocal
import CuspEdge
import CuspEdgeBound
import CuspEdgeGradient
import CuspEdgeHeight
import CuspEdgeMoments
import CuspGeometry
import CuspsIndex
import CuspsIndexFree
import CuspsIndexOrbits
import CuspsIndexScaling
import CuspsIndexWidth
import CuspTransfer
import Densities
import Diamonds
import Dilation
import Disk
import Displacement
import Domain
import DomainBoundary
import DomainCuspDeriv
import DomainEnergy
import DomainGap
import DomainIndex
import DomainMass
import DomainQuotient
import DomainVolume
import Filling
import FiniteCusp
import FiniteCuspBase
import FiniteCuspTail
import FiniteCuspTransport
import Forms
import Fricke
import FrickeAction
import FrickeBase
import Gauge
import GenusGrowth
import GenusGrowthBase
import GenusGrowthIntegral
import Geometry
import Gradient
import Hecke
import HexOrbit
import HilbertConstruction
import HilbertPrime
import Infimum
import Interface
import InterfaceCore
import InterfaceCusp
import InterfaceHecke
import Interior
import InteriorDisk
import InteriorLines
import InteriorMaximum
import Invariance
import Jets
import Kernel
import L3Digits
import LargeTrace
import Lattice
import LocalArithmetic
import LocalHecke
import Maass
import MetricBounds
import MetricLimit
import ModularIndex
import ModularIndexCount
import ModularIndexLift
import NonemptyTest
import Orbifold
import Orbit
import OrthogonalTrace
import OrthogonalTraceArea
import OrthogonalTraceCusp
import OrthogonalTraceKernel
import OrthogonalTracePair
import Plancherel
import PrimeGenus
import PrimeResults
import Primitive
import PrincipalMetric
import PrincipalResults
import Profile
import QTwo
import RankinArithmetic
import RankinConsequences
import RankinCount
import RankinFactors
import RankinMinimum
import RankinOrbit
import RankinPrimes
import RankinRecurrence
import RankinRows
import RankinTriangle
import RankinValue
import Rellich
import SelbergResults
import SeriesData
import Sharp
import Signs
import SlashBase
import SlashBranches
import SlashLaplace
import SlashMixed
import SlashOperators
import SlashPerm
import SlashPull
import SlashRows
import SlashWeight
import Smooth
import SobolevGraph
import SobolevGraphClosure
import SobolevGraphData
import SobolevGraphLinear
import SplitBranch
import SplitDefs
import SquarePair
import SquarePairBase
import SquareSum
import SquareSumShell
import Step
import SystoleAttainment
import SystoleCover
import SystoleGeodesic
import SystoleLoops
import SystoleMetric
import SystoleMinimum
import SystolePaper
import SystoleProduct
import SystoleSequence
import SystoleTrace
import TheoremB
import Tiles
import TraceAction
import TraceAdd
import TraceCosets
import TraceEndpoint
import Triangles
import TrivialLevel
import TwistedAction
import TwistedCusps
import TwistedFinite
import TwistedFormula
import TwistedHecke
import TwistedRegular
import UniformCover
import UniformCoverChart
import UniformCoverIntrinsic
import UniformCoverLift
import UniformCoverMaps
import Variational
import WeakSpectrum
import Weyl
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
#check Selberg.constructed_orders
#check Selberg.prime_geometric
#check Selberg.original_question
#check Selberg.theorem_A_weak
#check Selberg.theorem_A
#check Selberg.A_sequence
#check Selberg.A_unbounded
#check Fill.Lift.Slash.eigenspace_finite
#check Fill.Surface.rankinValue
#check Fill.Surface.cusp_exact
#check Fill.Surface.theorem_B
#check Fill.Surface.B_under_S
#check Fill.Surface.B_least
#check Fill.Surface.B_closed
#check Fill.Surface.family_sharp
#check Fill.Surface.B_example
#check Fill.Surface.infinitely_often
#check Fill.L3Digits.interval

#print Selberg.CovolumeFormula
#print Selberg.GaussBonnet
#print Selberg.CompactSpectrum
#print Selberg.NewTrace.Correspondence
#print Interface.Forms
#print Interface.FirstClause
#print Fill.Surface.Plancherel
#print Fill.Surface.CompactResolution
#print Fill.Surface.ModularCover
#print Fill.Surface.ModularCompactification

#check Selberg.NewTrace.newAt_iff_orthogonal
#check Selberg.NewTrace.correspondence_iff_orthogonal
#check Selberg.prime_and_sequence
#check Fill.Surface.B_unbounded
#check Fill.Surface.normalized_limit
#check Fill.Surface.unique_coefficient
#print Selberg.SpectralTransfer
#print Selberg.NewTrace.OrthogonalSpectrum
#print Selberg.NewTrace.OrthogonalAt
#print Selberg.NewTrace.CuspOrthogonal
#print Selberg.ClosedSurface
#print Selberg.HasGenus
#print Selberg.PosSpectrum
#print Fill.Surface.Expansion
#print Fill.Surface.Weak
#print Fill.Surface.positiveValues
#print Interface.EigenformsClause
#print Interface.Eigenvalues

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List String := ["ABridge", "AOrder", "AOrderAlgebra", "AOrderColours", "AOrderCompact", "AOrderConic", "AOrderDeterminant", "AOrderDiscrete", "AOrderExistence", "AOrderHilbert", "AOrderIntegral", "AOrderLocal", "AOrderMaximal", "AOrderOdd", "AOrderPacking", "AOrderPrimitive", "AOrderRamified", "AOrderReal", "AOrderSplitting", "AOrderTrace", "AOrderUnits", "Area", "AtCusps", "Atlas", "AtlasDisk", "AtlasEquivariance", "AtlasFilling", "Barrier", "ClosedBounds", "Commuting", "CommutingBase", "CommutingSums", "Comparison", "Completion", "Consequences", "Convergence", "Coordinates", "Curvature", "CurvatureLocal", "CuspEdge", "CuspEdgeBound", "CuspEdgeGradient", "CuspEdgeHeight", "CuspEdgeMoments", "CuspGeometry", "CuspsIndex", "CuspsIndexFree", "CuspsIndexOrbits", "CuspsIndexScaling", "CuspsIndexWidth", "CuspTransfer", "Densities", "Diamonds", "Dilation", "Disk", "Displacement", "Domain", "DomainBoundary", "DomainCuspDeriv", "DomainEnergy", "DomainGap", "DomainIndex", "DomainMass", "DomainQuotient", "DomainVolume", "Filling", "FiniteCusp", "FiniteCuspBase", "FiniteCuspTail", "FiniteCuspTransport", "Forms", "Fricke", "FrickeAction", "FrickeBase", "Gauge", "GenusGrowth", "GenusGrowthBase", "GenusGrowthIntegral", "Geometry", "Gradient", "Hecke", "HexOrbit", "HilbertConstruction", "HilbertPrime", "Infimum", "Interface", "InterfaceCore", "InterfaceCusp", "InterfaceHecke", "Interior", "InteriorDisk", "InteriorLines", "InteriorMaximum", "Invariance", "Jets", "Kernel", "L3Digits", "LargeTrace", "Lattice", "LocalArithmetic", "LocalHecke", "Maass", "MetricBounds", "MetricLimit", "ModularIndex", "ModularIndexCount", "ModularIndexLift", "NonemptyTest", "Orbifold", "Orbit", "OrthogonalTrace", "OrthogonalTraceArea", "OrthogonalTraceCusp", "OrthogonalTraceKernel", "OrthogonalTracePair", "Plancherel", "PrimeGenus", "PrimeResults", "Primitive", "PrincipalMetric", "PrincipalResults", "Profile", "QTwo", "RankinArithmetic", "RankinConsequences", "RankinCount", "RankinFactors", "RankinMinimum", "RankinOrbit", "RankinPrimes", "RankinRecurrence", "RankinRows", "RankinTriangle", "RankinValue", "Rellich", "SelbergResults", "SeriesData", "Sharp", "Signs", "SlashBase", "SlashBranches", "SlashLaplace", "SlashMixed", "SlashOperators", "SlashPerm", "SlashPull", "SlashRows", "SlashWeight", "Smooth", "SobolevGraph", "SobolevGraphClosure", "SobolevGraphData", "SobolevGraphLinear", "SplitBranch", "SplitDefs", "SquarePair", "SquarePairBase", "SquareSum", "SquareSumShell", "Step", "SystoleAttainment", "SystoleCover", "SystoleGeodesic", "SystoleLoops", "SystoleMetric", "SystoleMinimum", "SystolePaper", "SystoleProduct", "SystoleSequence", "SystoleTrace", "TheoremB", "Tiles", "TraceAction", "TraceAdd", "TraceCosets", "TraceEndpoint", "Triangles", "TrivialLevel", "TwistedAction", "TwistedCusps", "TwistedFinite", "TwistedFormula", "TwistedHecke", "TwistedRegular", "UniformCover", "UniformCoverChart", "UniformCoverIntrinsic", "UniformCoverLift", "UniformCoverMaps", "Variational", "WeakSpectrum", "Weyl"]
  let mut n : Nat := 0
  let mut total : Nat := 0
  let mut m : Nat := 0
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if modules.contains mod.toString then
      m := m + 1
      for c in env.header.moduleData[idx]!.constants do
        if let .axiomInfo _ := c then throwError "Unexpected principle {c.name}"
        if c.isTheorem then
          total := total + 1
          let axs ← collectAxioms c.name
          for ax in axs do
            unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "Unexpected principle {ax} in {c.name}"
          if c.name.isInternal then continue
          logInfo m!"{mod}  {c.name}  {axs}"
          n := n + 1
  unless m == modules.length do throwError "Not all source modules imported"
  logInfo m!"All local proofs checked, {total} theorem declarations ({n} named) from {m} modules"


#check Fill.Surface.elementary_ratio
