import ALWZ
import OAI.Combinatorics.Sunflower.FixedBase

/-! # Discharge the classical theorem by importing the OpenAI development -/

namespace ALWZ

theorem both : Conjecture51 ∧ Conjecture52 :=
  via_upstream OAI.Combinatorics.Sunflower.erdosRadoSunflower.{0}

theorem conjecture_51 : Conjecture51 := both.1
theorem conjecture_52 : Conjecture52 := both.2

#print axioms ALWZ.both
#print axioms ALWZ.conjecture_51
#print axioms ALWZ.conjecture_52

end ALWZ
