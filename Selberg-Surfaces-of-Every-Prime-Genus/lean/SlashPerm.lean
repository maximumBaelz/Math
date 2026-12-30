import SplitDefs
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

variable {l : Good M} {i j k : Option (Fin l.val)}
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

theorem left_unique (h : SL(2,ℤ)) (e : α l i = (h:Mat)*α l j) : i=j := by
  have bad : ¬ (l.val : ℤ) ∣ 1 := by
    intro h
    have : l.val ∣ 1 := by exact_mod_cast h
    exact l.property.1.not_dvd_one this
  have r (a b : Fin 2) : (l.val:ℤ) ∣ (α l i * (α l j).adjugate) a b := by
    rw [e,Matrix.mul_assoc,Matrix.mul_adjugate,det_α,Matrix.mul_smul,Matrix.mul_one]
    exact ⟨h a b,rfl⟩
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some n =>
      exact False.elim (bad (by simpa [α,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two] using r 1 1))
  | some m =>
    cases j with
    | none =>
      exact False.elim (bad (by simpa [α,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two] using r 0 0))
    | some n =>
      have hv : (l.val:ℤ) ∣ -(n.val:ℤ)+m.val := by
        simpa [α,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two] using r 0 1
      have hm := m.isLt
      have hn := n.isLt
      have hx : -(n.val:ℤ) + m.val = 0 :=
        Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by omega)
      exact congrArg some (Fin.ext (by omega))

theorem param_inj (g h h' : SL(2,ℤ)) (ei : α l i * (g:Mat) = (h:Mat)* α l j)
    (ek : α l k * (g:Mat) = (h':Mat)* α l j) : i = k := by
  apply left_unique (h * h'⁻¹)
  have aux : α l i * (g:Mat) = (↑(h * h'⁻¹):Mat)*α l k * (g:Mat) := by
    rw [ei, Matrix.mul_assoc, ek, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel_right]
  have e := congrArg (fun A : Mat => A * (↑g⁻¹:Mat)) aux
  simpa only [Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul,mul_inv_cancel,
    SpecialLinearGroup.coe_one,Matrix.mul_one] using e

end Fill.Lift.Slash
