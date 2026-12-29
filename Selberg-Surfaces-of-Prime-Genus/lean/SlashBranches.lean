import SlashRows
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

variable {d : (ZMod M)ˣ} {g : SL(2, ℤ)}

def branch (l : Good M) (b : ℕ) (z : ℍ) : ℍ :=
  ⟨((z:ℂ) + b)/l.val, by
    rw [← Complex.ofReal_natCast l.val,Complex.div_ofReal_im,Complex.add_im,
      Complex.natCast_im, add_zero]
    exact div_pos z.im_pos (by exact_mod_cast l.property.1.pos)⟩

theorem denom (g : SL(2, ℤ)) (z : ℍ) :
    (g 1 0:ℂ)*z + (g 1 1:ℂ) ≠ 0 := by
  rw [← ModularGroup.denom_apply]
  exact denom_ne_zero _ _

theorem split_big (l : Good M) (hg : Rep d g) (ec : (g 1 0 : ZMod l.val) = 0) :
    ∃ h, Rep d h ∧ ∀ z : ℍ, dilate l.property.1.pos (g • z) = h • dilate l.property.1.pos z := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ec
  have hdet := g.det_coe
  rw [det_fin_two,hk] at hdet
  let h : SL(2,ℤ) := ⟨!![g 0 0,l.val*g 0 1;k,g 1 1],by
    simp [det_fin_two]
    linear_combination hdet⟩
  have hc : (k : ZMod M) = 0 := by
    have e := hg.c
    rw [hk, Int.cast_mul,Int.cast_natCast] at e
    have e' : ((primeUnit l : ZMod M) * k) = 0 := e
    simpa [← mul_assoc] using congrArg (fun y : ZMod M => (↑(primeUnit l)⁻¹:ZMod M)*y) e'
  refine ⟨h, ⟨hc,hg.dval⟩, fun z => ?_⟩
  apply UpperHalfPlane.ext
  change (l.val:ℂ)*((g • z:ℍ):ℂ) = _
  rw [action,action,hk]
  simp [h, dilate]
  ring

theorem split_small (l : Good M) (hg : Rep d g)
    (ea : (g 0 0 : ZMod l.val) = 1) (eb : (g 0 1 : ZMod l.val) = 0)
    (ec : (g 1 0 : ZMod l.val) = 0) (ed : (g 1 1 : ZMod l.val) = 1) (b : ℕ) :
    ∃ h, Rep d h ∧ ∀ z : ℍ, branch l b (g • z) = h • branch l b z := by
  have hdiv : (l.val:ℤ) ∣ g 0 1 + b*g 1 1 - b*(g 0 0 + b*g 1 0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [ea,eb,ec,ed]
  obtain ⟨k,hk⟩ := hdiv
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  let h : SL(2,ℤ) := ⟨!![g 0 0 + b*g 1 0,k; l.val*g 1 0,g 1 1-b*g 1 0],by
    simp [det_fin_two]
    linear_combination hdet + g 1 0 * hk⟩
  refine ⟨h,by constructor <;> simp [h, hg.c, hg.dval], fun z => ?_⟩
  apply UpperHalfPlane.ext
  change (((g • z:ℍ):ℂ)+b)/(l.val:ℂ) = _
  rw [action,action]
  have hn : (l.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (l.property.1.ne_zero)
  have hz := denom g z
  have hk' : (g 0 1:ℂ) + b*(g 1 1:ℂ) - b*((g 0 0:ℂ) + b*(g 1 0:ℂ)) =
      l.val*(k:ℂ) := by exact_mod_cast hk
  have hd : (h 1 0:ℂ)*(branch l b z : ℂ) + (h 1 1:ℂ) =
      (g 1 0:ℂ)*z + (g 1 1:ℂ) := by
    simp [h,branch]
    field_simp
    ring
  have e (A B C : ℂ) (hC : C ≠ 0) : A/C + B = (A+B*C)/C := by
    rw [add_div,mul_div_cancel_right₀ _ hC]
  rw [hd, e _ _ _ hz, div_right_comm]
  apply congrArg (fun t : ℂ => t / ((g 1 0:ℂ)*z + (g 1 1:ℂ)))
  simp [h,branch]
  field_simp
  linear_combination hk'

end Fill.Lift.Slash
