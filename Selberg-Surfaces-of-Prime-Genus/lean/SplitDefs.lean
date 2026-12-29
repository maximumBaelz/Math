import SlashBranches
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

def α (l : Good M) : Option (Fin l.val) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l.val:ℤ),0;0,1]
  | some b => !![1,(b.val:ℤ);0,(l.val:ℤ)]

def branchAt (l : Good M) : Option (Fin l.val) → ℍ → ℍ
  | none => dilate l.property.1.pos
  | some b => branch l b.val

@[simp] theorem det_α (l : Good M) (i : Option (Fin l.val)) : (α l i).det = l.val := by
  cases i <;> simp [α,Matrix.det_fin_two]

end Fill.Lift.Slash
