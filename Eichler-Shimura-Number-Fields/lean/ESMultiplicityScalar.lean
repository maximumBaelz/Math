import ESSchurRepeatedC
set_option autoImplicit false
noncomputable section
open Matrix
namespace NumberFieldES

theorem multiplicity_scalar {F : Type} [Field F] (U : Matrix (Fin 2) (Fin 2) F)
    (c : F) (h : ∀ (x : Fin 2 → Fin 2 → F) (i j : Fin 2),
      c * x i j = ∑ r, U i r * x r j) :
    U = algebraMap F (Matrix (Fin 2) (Fin 2) F) c := by
  ext i j
  simpa [Matrix.algebraMap_matrix_apply] using
    (h (fun r _ => if r = j then 1 else 0) i 0).symm
end NumberFieldES
#print axioms NumberFieldES.multiplicity_scalar