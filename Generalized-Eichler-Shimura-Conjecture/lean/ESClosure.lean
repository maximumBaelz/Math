import Mathlib

/-!
# Compatibility of algebraic closures along intermediate fields

This gives the change of closure needed to compare the fixed global
algebraic closure with the algebraic closure of a number field.
-/

set_option autoImplicit false

namespace NumberFieldES.Frobenius

private theorem tf (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L] :
    Module.IsTorsionFree K L := inferInstance

/-- An algebraic closure of a field remains an algebraic closure of
each of its intermediate fields. -/
theorem closure_choice (F : Type*) [Field F] (K : IntermediateField F (AlgebraicClosure F)) :
    Nonempty (AlgebraicClosure F ≃ₐ[K] AlgebraicClosure K) := by
  let _ : IsAlgClosure K (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  let _ := tf K (AlgebraicClosure F)
  let _ := tf K (AlgebraicClosure K)
  exact ⟨IsAlgClosure.equiv K (AlgebraicClosure F) (AlgebraicClosure K)⟩

end NumberFieldES.Frobenius

#print axioms NumberFieldES.Frobenius.closure_choice