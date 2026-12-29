import Mathlib.Algebra.Field.ZMod
import SplitDefs

/-! Hermite representatives of determinant-l matrices and their Möbius maps. -/
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private theorem decomposition (l : Good M) (A : Mat) (hd : A.det = l.val) :
    ∃ (h : SL(2,ℤ)) (j : Option (Fin l.val)), A = (h : Mat) * α l j := by
  let : Fact (Nat.Prime l.val) := ⟨l.property.1⟩
  have hn : (l.val:ℤ) ≠ 0 := by exact_mod_cast l.property.1.ne_zero
  rw [Matrix.det_fin_two] at hd
  by_cases hz : (A 0 0 : ZMod l.val) = 0 ∧ (A 1 0 : ZMod l.val) = 0
  · obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.1
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.2
    rw [ha,hc] at hd
    let h : SL(2,ℤ) := ⟨!![a,A 0 1;c,A 1 1],by
      simp [det_fin_two]
      apply mul_left_cancel₀ hn
      linear_combination hd⟩
    refine ⟨h,none,?_⟩
    ext r s
    fin_cases r <;> fin_cases s <;> simp [h,α,Matrix.mul_apply,Fin.sum_univ_two,ha,hc,mul_comm]
  have e : (A 0 0 : ZMod l.val)*A 1 1 - (A 0 1 : ZMod l.val)*A 1 0 = 0 := by
    simpa using congrArg (fun t : ℤ => (t:ZMod l.val)) hd
  obtain ⟨u,hu,hv⟩ : ∃ u : ZMod l.val, (A 0 0 : ZMod l.val)*u = A 0 1 ∧
      (A 1 0 : ZMod l.val)*u = A 1 1 := by
    by_cases hz' : (A 0 0 : ZMod l.val) = 0
    · have hc := fun h => hz ⟨hz',h⟩
      refine ⟨(A 1 1 : ZMod l.val)/(A 1 0:ZMod l.val),?_,mul_div_cancel₀ _ hc⟩
      rw [hz',zero_mul] at e ⊢
      exact ((mul_eq_zero.mp (by simpa using e : (A 0 1 : ZMod l.val)*A 1 0 = 0)).resolve_right hc).symm
    · refine ⟨(A 0 1 : ZMod l.val)/(A 0 0:ZMod l.val),mul_div_cancel₀ _ hz',?_⟩
      rw [← mul_div_assoc,div_eq_iff hz']
      linear_combination -e
  let b : Fin l.val := ⟨u.val,u.val_lt⟩
  have hb : (b.val : ZMod l.val) = u := ZMod.natCast_zmod_val _
  have h₁ : (l.val:ℤ) ∣ A 0 1 - A 0 0*b.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hb,hu]
  have h₂ : (l.val:ℤ) ∣ A 1 1 - A 1 0*b.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hb,hv]
  obtain ⟨B,hB⟩ := h₁
  obtain ⟨D,hD⟩ := h₂
  let h : SL(2,ℤ) := ⟨!![A 0 0,B;A 1 0,D],by
    simp [det_fin_two]
    apply mul_left_cancel₀ hn
    linear_combination hd - A 0 0*hD + A 1 0*hB⟩
  refine ⟨h,some b,?_⟩
  ext r s
  fin_cases r <;> fin_cases s <;> simp [h,α,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination hB
  · linear_combination hD

private def Send (A : Mat) (z w : ℍ) :=
  ∃ d : ℂ, d ≠ 0 ∧ (A 0 0:ℂ)*z + A 0 1 = d*w ∧ (A 1 0:ℂ)*z + A 1 1 = d

private theorem Send.unique {A : Mat} {z w w' : ℍ} (h : Send A z w) (h' : Send A z w') :
    w = w' := by
  obtain ⟨d,hd,e,f⟩ := h
  obtain ⟨u,_,e',f'⟩ := h'
  rw [← f',f] at e'
  exact UpperHalfPlane.ext (mul_left_cancel₀ hd (e.symm.trans e'))

private theorem Send.mul {A B : Mat} {z w v : ℍ} (h : Send A w v) (h' : Send B z w) :
    Send (A*B) z v := by
  obtain ⟨d,hd,e,f⟩ := h
  obtain ⟨u,hu,e',f'⟩ := h'
  refine ⟨d*u,mul_ne_zero hd hu,?_,?_⟩ <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
  · linear_combination (A 0 0:ℂ)*e' + (A 0 1:ℂ)*f' + u*e
  · linear_combination (A 1 0:ℂ)*e' + (A 1 1:ℂ)*f' + u*f

private theorem send_sl (g : SL(2,ℤ)) (z : ℍ) : Send g z (g • z) := by
  refine ⟨_,denom g z,?_,rfl⟩
  rw [action,mul_div_cancel₀ _ (denom g z)]

private theorem send_branch (l : Good M) (i : Option (Fin l.val)) (z : ℍ) :
    Send (α l i) z (branchAt l i z) := by
  cases i with
  | none => exact ⟨1,one_ne_zero,by simp [α,branchAt,dilate],by simp [α]⟩
  | some b =>
    have h : (l.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.property.1.ne_zero
    exact ⟨_,h,by simp [α,branchAt,branch,mul_div_cancel₀ _ h],by simp [α]⟩

theorem exists_split (l : Good M) (i : Option (Fin l.val)) (g : SL(2,ℤ)) :
    ∃ (h : SL(2,ℤ)) (j : Option (Fin l.val)),
      α l i * (g : Matrix (Fin 2) (Fin 2) ℤ) =
        (h : Matrix (Fin 2) (Fin 2) ℤ) * α l j ∧
      ∀ z : ℍ, branchAt l i (g • z) = h • branchAt l j z := by
  obtain ⟨h,j,he⟩ := decomposition l (α l i * g.val)
    (by rw [Matrix.det_mul,det_α,g.property,mul_one])
  refine ⟨h,j,he,fun z => ?_⟩
  have hh := (send_branch l i (g • z)).mul (send_sl g z)
  rw [he] at hh
  exact hh.unique ((send_sl h _).mul (send_branch l j z))

end Fill.Lift.Slash
