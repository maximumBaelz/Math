import SlashPerm
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

def weight (l : Good M) : Option (Fin l.val) → (ZMod M)ˣ
  | none => primeUnit l
  | some _ => 1

theorem wt_l (l : Good M) (i : Option (Fin l.val)) :
    (α l i 0 0 : ZMod M) = (weight l i : ZMod M) := by
  cases i <;> simp [α,weight,primeUnit]

theorem wt_r (l : Good M) (i : Option (Fin l.val)) :
    (α l i 1 1 : ZMod M) = ((primeUnit l : ZMod M) * ↑(weight l i)⁻¹) := by
  cases i with
  | none =>
    change _ = ((primeUnit l:ZMod M) * ↑(primeUnit l)⁻¹)
    simp [α]
  | some j => simp [α,weight,primeUnit]

theorem wt_c (l : Good M) (i : Option (Fin l.val)) :
    α l i 1 0 = 0 := by cases i <;> simp [α]

theorem wt_rep {l : Good M} {i j : Option (Fin l.val)} {g h : SL(2,ℤ)}
    (hg : gammaOne M g) (e : α l i * (g : Mat) = (h:Mat)*α l j) :
    Rep (weight l j * (weight l i)⁻¹) h := by
  have hg' := gamma_iff.mp hg
  have hx (b : Fin 2) := congrArg (fun A : Mat => (A 1 b : ZMod M)) e
  have hc := hx 0
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_mul,wt_c,
    hg'.c,zero_mul,mul_zero,add_zero,zero_add,wt_l] at hc
  have hh : (h 1 0 : ZMod M) = 0 := by
    simpa only [mul_assoc,Units.mul_inv,mul_one,zero_mul] using
      congrArg (fun z : ZMod M => z*↑(weight l j)⁻¹) hc.symm
  have hd := hx 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul,wt_c,
    hh,zero_mul,zero_add,hg'.dval, Units.val_one,mul_one,wt_r] at hd
  refine ⟨hh,?_⟩
  calc
    (h 1 1 : ZMod M) = h 1 1 * ((primeUnit l:ZMod M) * ↑(weight l j)⁻¹) *
      (↑(primeUnit l)⁻¹ * ↑(weight l j) : ZMod M) := by
        rw [mul_assoc, mul_mul_mul_comm (primeUnit l:ZMod M),Units.mul_inv,Units.inv_mul,
          one_mul,mul_one]
    _ = _ := by
      rw [← hd, mul_mul_mul_comm, Units.mul_inv, one_mul, mul_comm, Units.val_mul]

end Fill.Lift.Slash

