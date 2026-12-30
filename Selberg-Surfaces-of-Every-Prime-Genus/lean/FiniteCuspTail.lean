import FiniteCuspTransport
import TwistedFinite

/-! In every cusp chart the average over a period is zero.
A derivative bound therefore gives uniform decay in the height. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Lift.Slash

open UpperHalfPlane Set
open scoped MatrixGroups
variable {M : ℕ} {μ C B : ℝ}

theorem eigenspace_invariant (v : eigenspace M μ) : invariant M v.val :=
  fun g hg => v.property.2.1 g ⟨hg.1,hg.2.2.1,hg.2.2.2⟩

/-- The constant in the tail estimate is independent of both the cusp and the function. -/
theorem GradientControl.cusp_decay (h : GradientControl μ C) (hM : 0 < M)
    (v : eigenspace M μ) (hb : ∀ z : ℍ, ‖v.val z‖ ≤ B) (g : SL(2,ℤ)) (z : ℍ) :
    ‖v.val (g • z : ℍ)‖ ≤ C * B / z.im * M := by
  have hr := v.property.1
  have hB := (norm_nonneg _).trans (hb z)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have havg := (periodic (eigenspace_invariant v) g z.im_pos).intervalIntegral_add_eq z.re 0
  rw [zero_add, hr.cusp g z.im z.im_pos] at havg
  let F := fun t => v.val (g • z : ℍ) - slice v.val g z.im_pos t
  have hF : (∫ t in z.re..z.re + M, F t) = (M : ℝ) • v.val (g • z : ℍ) := by
    unfold F
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((slice_cont hr.sm g z.im_pos).intervalIntegrable _ _),
      intervalIntegral.integral_const, havg, sub_zero, add_sub_cancel_left]
  have hu : ∀ t ∈ uIoc z.re (z.re + M), ‖F t‖ ≤ C * B / z.im * M := by
    intro t ht
    rw [uIoc_of_le (le_add_of_nonneg_right hM'.le)] at ht
    have hw : ‖(z : ℂ) - point t z.im z.im_pos‖ ≤ (M : ℝ) := by
      have hsub : (z : ℂ) - point t z.im z.im_pos = ((z.re - t : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [point]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1,ht.2]
    exact (h.lipschitz hr.sm hr.eig hb g z.im_pos (z := z) (w := point t z.im z.im_pos)
      le_rfl le_rfl).trans (mul_le_mul_of_nonneg_left hw
        (div_nonneg (mul_nonneg h.pos.le hB) z.im_pos.le))
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hu
  rw [hF, norm_smul, Real.norm_of_nonneg hM'.le, add_sub_cancel_left, abs_of_pos hM',
    mul_comm (M : ℝ)] at hI
  exact le_of_mul_le_mul_right hI hM'

end Fill.Lift.Slash
