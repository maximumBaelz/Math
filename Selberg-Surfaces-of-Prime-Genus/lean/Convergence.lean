import Coordinates
import CuspTransfer
import Mathlib.NumberTheory.Modular
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill


open UpperHalfPlane Matrix
open scoped MatrixGroups
namespace Rows

theorem tnn (i : I) (z : ℍ) : 0 ≤ term z.re z.im i := by
  rcases i with i|i
  · exact sq_nonneg _
  · exact weight_nonneg ..

theorem control (z w : ℍ) (i : I) (hx : |z.re-w.re| < w.im)
    (h1 : z.im < 2*w.im) (h2 : w.im < 2*z.im) :
    ‖term w.re w.im i‖ ≤ 144 * term z.re z.im i := by
  have e : U z.re i - U w.re i = c i * (z.re-w.re) := by unfold U; ring
  have hd : (U z.re i - U w.re i)^2 ≤ V w.im i ^ 2 := by
    rw [e,V,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (by
      rw [← sq_abs (z.re-w.re)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx.le 2) (sq_nonneg _)
  have hv : V z.im i ^ 2 ≤ 4 * V w.im i ^ 2 := by
    unfold V
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z.im_pos.le h1.le 2) (sq_nonneg (c i))]
  have hden : den z.re z.im i ≤ 6 * den w.re w.im i := by
    unfold den
    nlinarith [sq_nonneg (U z.re i - 2*U w.re i),sq_nonneg (U w.re i)]
  have hp := denom_pos z.re z.im_pos i
  have hq := denom_pos w.re w.im_pos i
  have hkeep : 0 ≤ keep i := by
    rcases i with i|i
    · exact zero_le_one
    · simp [keep]; split <;> norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (tnn i w),formula,formula]
  calc
    _ ≤ keep i * (2*z.im)^2 / (den z.re z.im i/6)^2 := by
      have : den z.re z.im i / 6 ≤ den w.re w.im i := by linarith
      gcongr
    _ = _ := by field_simp; ring

theorem cont_series (z : ℍ) (hy : 1/2 ≤ z.im) :
    ContinuousAt (fun w : ℍ => series w.re w.im) z := by
  let S : Set ℍ := {w | |z.re-w.re| < w.im ∧ z.im < 2*w.im ∧ w.im < 2*z.im}
  have hm : S ∈ 𝓝 z := by
    have h1 : IsOpen {w : ℍ | |z.re-w.re| < w.im} := isOpen_lt (by fun_prop) continuous_im
    have h2 : IsOpen {w : ℍ | z.im < 2*w.im} := isOpen_lt continuous_const (by fun_prop)
    have h3 : IsOpen {w : ℍ | w.im < 2*z.im} := isOpen_lt continuous_im continuous_const
    have ho : IsOpen S := h1.inter (h2.inter h3)
    exact ho.mem_nhds (by simp [S,z.im_pos])
  have h (i : I) : ContinuousOn (fun w : ℍ => term w.re w.im i) S := by
    simp_rw [formula]
    apply Continuous.continuousOn
    exact Continuous.div (by fun_prop) (by unfold den U V; fun_prop)
      (fun w => pow_ne_zero _ (denom_pos w.re w.im_pos i).ne')
  exact (continuousOn_tsum h ((sum_all z.re hy).summable.mul_left 144)
    (fun i w hw => control z w i hw.1 hw.2.1 hw.2.2)).continuousAt hm
end Rows
end Fill

