import SelbergLink

/-!
This module is a check of a statement, separate from the mathematical deductions
in SelbergLink. The challenge encodes missing proofs inside definitions using
sorryAx. That axiom occurs even in the type of the full input. We report this
dependency explicitly. The declaration below projects from a variable, and
the comparison reads only the type of the indicated challenge theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SelbergLink

/-- The full eight-conjunct type in the public challenge, lines 37647–37648. -/
def Statement : Prop :=
    Quarter.EigenvaluesAreAlgebraic ∧ MainClauses.ArithmeticGeometry.MaassFormsAdelic.Result ∧ MainClauses.ArithmeticGeometry.Newform.LocalGlobal ∧ FiniteCoverTheory.Statement.ArtinAtEveryPrime ∧
    SectionsAndComplements.Close.Two.RankTwoAndConverse ∧ SectionsAndComplements.Close.Two.Existence ∧ MainClauses.ArithmeticGeometry.Congruence.EigenvalueOneQuarterClassicalForms ∧ MainClauses.ArithmeticGeometry.Congruence.Conductor

/-- Project from a hypothetical proof of the exact eight-part type. -/
theorem check_projection (h : Statement) : Fields :=
  fun M pos ψ =>
    ⟨fun g b => ((h.2.1.forms M pos ψ).1.eigenforms g b).1,
      (h.2.1.forms M pos ψ).2⟩

end SelbergLink

#print axioms MainClauses.ArithmeticGeometry.MaassFormsAdelic.Result
#print axioms SelbergLink.Statement
#print axioms SelbergLink.check_projection
#print SelbergLink.check_projection

open Lean in
run_cmd do
  let source ← getConstInfo ``Results.eigenvalue_one_quarter_implies_artin
  let .defnInfo target ← getConstInfo ``SelbergLink.Statement
    | throwError "Local statement missing"
  unless source.type == target.value do
    throwError "The upstream theorem type and the local statement differ"
  logInfo "Exact check passed for the full eight-part type. No proof term used in comparison."
  let .thmInfo check ← getConstInfo ``SelbergLink.check_projection
    | throwError "Projection check missing"
  let names := check.value.getUsedConstants
  if names.contains ``Results.eigenvalue_one_quarter_implies_artin || names.contains ``sorryAx then
    throwError "The projection body directly references a placeholder"
  logInfo m!"Direct constants in the projection body: {names}"

