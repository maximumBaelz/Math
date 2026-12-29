import Signs
import CuspTransfer
import Mathlib.NumberTheory.Modular
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill


open UpperHalfPlane Matrix
open scoped MatrixGroups
namespace Rows

def act (g : SL(2, ℤ)) (v : Row) : Row :=
  (v.1*g 0 0+v.2*g 1 0, v.1*g 0 1+v.2*g 1 1)

theorem act_mul (g h : SL(2, ℤ)) (v : Row) : act h (act g v) = act (g*h) v := by
  ext <;> simp [act, SpecialLinearGroup.coe_mul, Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem act_inv (g : SL(2, ℤ)) (v : Row) : act g⁻¹ (act g v) = v := by
  rw [act_mul,mul_inv_cancel]
  simp [act]

def perm (g : SL(2, ℤ)) : Row ≃ Row :=
  ⟨act g,act g⁻¹,act_inv g,by intro v; simpa only [inv_inv] using act_inv g⁻¹ v⟩

def bottom (g : SL(2, ℤ)) : Row := (g 1 0, g 1 1)

theorem lift_row {v : Row} (hv : IsCoprime v.1 v.2) : ∃ g : SL(2, ℤ), bottom g = v := by
  obtain ⟨g,_,he⟩ := ModularGroup.bottom_row_surj
    (show ![v.1,v.2] ∈ {a : Fin 2 → ℤ | IsCoprime (a 0) (a 1)} from hv)
  refine ⟨g, Prod.ext (congrFun he 0) (congrFun he 1)⟩

theorem bottom_mul (h g : SL(2, ℤ)) : bottom (h*g) = act g (bottom h) := by
  simp [bottom,act,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]

theorem coprime_act (g : SL(2, ℤ)) (v : Row) (hv : IsCoprime v.1 v.2) :
    IsCoprime (act g v).1 (act g v).2 := by
  obtain ⟨h,rfl⟩ := lift_row hv
  rw [← bottom_mul]
  exact ModularGroup.bottom_row_coprime (h*g)

theorem at_bottom (z : ℍ) (g : SL(2, ℤ)) : total z (bottom g) = (g • z : ℍ).im^2 := by
  simp only [total, show IsCoprime (bottom g).1 (bottom g).2 from
    ModularGroup.bottom_row_coprime g, ↓reduceIte]
  rw [ModularGroup.im_smul_eq_div_normSq,
    ModularGroup.denom_apply,div_pow]
  rfl

theorem transform (z : ℍ) (g : SL(2, ℤ)) (v : Row) :
    total (g • z) v = total z (act g v) := by
  by_cases h : IsCoprime v.1 v.2
  · obtain ⟨u,rfl⟩ := lift_row h
    rw [← bottom_mul,at_bottom,at_bottom,mul_smul]
  · have hh : ¬ IsCoprime (act g v).1 (act g v).2 := by
      intro hc
      have h' := coprime_act g⁻¹ _ hc
      rw [act_inv] at h'
      exact h h'
    simp [total,h,hh]

theorem modular (g : SL(2, ℤ)) (z : ℍ) : E (g • z) = E z := by
  unfold E
  simp_rw [transform]
  exact congrArg (fun r : ℝ => r/2) ((perm g).tsum_eq (total z))

end Rows
end Fill

