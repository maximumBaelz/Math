import ESRosatiTrace
import Results.Clauses.AbelianVarieties.Assembly.ComparisonOfStatements
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.Main

/-!
# The Rosati input in the full gln environment

Build this module with the project dependencies compiled against the
proof-bearing gln modules. The standalone Challenge environment omits
both the theorem and the comparison maps.

Upstream revision 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474
* ComparisonOfStatements.lean 0410348f89cc22ced2f6b3fe9701b5940f9ff890
* Rosati/Main.lean 1fab266dd9d76cb8062cfb618d705f3a8457c4b7
* TateModule/Statements.lean 964b0aeda396bc5cab99e04587af552f7d1f8e33
* Statement/TateModule.lean 69839fccde6175ed323fbeac42faa2e5e50251ea
* Weights/Statement.lean d8ca478e6b73a3b3cb7fb34aef1ad0c6535eb07c
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NumberFieldES.Definite
open MainClauses.AbelianCuspForms.Bridge (toAbelianVarietyModel tateModuleToModel)

theorem rosati_transfer (h : AbelianMotives.ClassicalResults₂.StRosati) : RosatiStatement := by
  intro K _ _ A ℓ _ n ρ S
  exact h K (toAbelianVarietyModel A) ℓ n ρ (tateModuleToModel S)

/-- The actual upstream theorem, expressed using the project's Tate coordinates. -/
theorem rosati_from_gln : RosatiStatement :=
  rosati_transfer AbelianMotives.ClassicalResults₂.rosati

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.rosati_transfer
#print axioms NumberFieldES.Definite.rosati_from_gln

