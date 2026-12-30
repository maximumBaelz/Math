import Mathlib

/-!
An example showing the factor two in the pointwise fixed-point lemma
cannot in general be removed. This asserts only a fact about cocycles
of finite groups, without any local field condition.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GW

def defect (x : (ZMod 8)ˣ) : ZMod 8 :=
  if x.val = 3 ∨ x.val = 5 then 4 else 0

theorem defect_cocycle : ∀ g h, defect (g*h) = defect g + g.val * defect h := by
  decide

theorem defect_local : ∀ g, ∃ i : ZMod 8, defect g = i - g.val * i := by
  decide

theorem defect_not_global : ¬∃ i : ZMod 8, ∀ g, defect g = i - g.val * i := by
  decide

theorem defect_double : ∀ g, 2 * defect g = 0 := by
  decide

end GW
#print axioms GW.defect_cocycle
#print axioms GW.defect_local
#print axioms GW.defect_not_global
#print axioms GW.defect_double

