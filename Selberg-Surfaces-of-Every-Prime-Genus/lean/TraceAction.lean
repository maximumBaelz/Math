import TraceCosets
import TraceAdd
import FrickeBase
set_option autoImplicit false
noncomputable section
namespace Selberg
open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff
namespace NewTrace

variable {q r : ℕ} {a b : ℤ} {f u : TestFn} {μ : ℝ}

def branch (hq : q.Prime) (i : ℕ) (z : ℍ) : ℍ :=
  ⟨((z:ℂ)+i)/q, by
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos z.im_pos (by exact_mod_cast hq.pos)⟩

theorem branch_action (hq : q.Prime) (h : (q:ℤ)*a - (r:ℤ)*b = 1)
    (i : Fin q) (z : ℍ) :
    rep h (some i) • z = Fricke.w q r a b h hq.pos (branch hq i z) := by
  have eq : Fill.Lift.dilate hq.pos (branch hq i z) = Fill.Lift.tau i.val • z := by
    apply UpperHalfPlane.ext
    rw [Fill.Lift.action]
    change (q:ℂ)*(((z:ℂ)+i.val)/q) = _
    rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne_zero : (q:ℂ) ≠ 0)]
    simp [Fill.Lift.tau]
  rw [Fricke.w,eq,← mul_smul]
  congr 1
  apply Subtype.ext
  change (_: Matrix (Fin 2) (Fin 2) ℤ) = (Fricke.g q r a b h).val * (Fill.Lift.tau i.val).val
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [rep,Fricke.g,Fill.Lift.tau,Matrix.mul_apply,Fin.sum_univ_two]

/-- A consequence of the trace defined over the actual cosets. -/
theorem trace_relation (hq : q.Prime) (h : (q:ℤ)*a - (r:ℤ)*b = 1)
    (hk : Kernel q r (fun z => f z))
    (hu : ∀ z : ℍ, u z = f (Fricke.w q r a b h hq.pos z)) (z : ℍ) :
    (∑ i ∈ Finset.range q, u (((z:ℂ)+i)/q)) = - f z := by
  have he := hk (rep h) (representatives hq h) z
  rw [Fintype.sum_option] at he
  simp only [show rep h none = 1 from rfl,one_smul,branch_action hq h,← hu] at he
  rw [← Fin.sum_univ_eq_sum_range]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)

theorem bad_vector (hf : Cusp (q*r) f μ) (hu : Cusp (q*r) u μ)
    (left : ∀ z : ℍ, (∑ i ∈ Finset.range q, u (((z:ℂ)+i)/q)) = - f z)
    (right : ∀ z : ℍ, (∑ i ∈ Finset.range q, f (((z:ℂ)+i)/q)) = - u z) :
    ∃ v c, Cusp (q*r) v μ ∧ HeckeEq (q*r) q v c ∧
      (c = (Real.sqrt q:ℂ)⁻¹ ∨ c = -(Real.sqrt q:ℂ)⁻¹) := by
  by_cases ha : ∃ z : ℍ, (f+u) z ≠ 0
  · refine ⟨f+u,-(Real.sqrt q:ℂ)⁻¹,add_cusp hf hu ha,?_,Or.inr rfl⟩
    intro z
    simp only [ite_eq_left (dvd_mul_right q r),zero_add,Pi.add_apply,Finset.sum_add_distrib,
      right z,left z]
    ring
  · push Not at ha
    refine ⟨f,(Real.sqrt q:ℂ)⁻¹,hf,?_,Or.inl rfl⟩
    intro z
    have he := ha z
    rw [Pi.add_apply] at he
    rw [ite_eq_left (dvd_mul_right q r),zero_add,right z,← eq_neg_of_add_eq_zero_left he]

end NewTrace
end Selberg

