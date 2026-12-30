import AOrderConic
import AOrderSplitting

/-! The real place in terms of the same Hilbert conic as the finite places. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
open Matrix
variable {a b : ℚ}

private theorem matrices_not_domain : ¬ IsDomain M₂ := by
  intro h
  let x : M₂ := !![1, 0; 0, 0]
  let y : M₂ := !![0, 0; 0, 1]
  have he : x * y = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, y, Matrix.mul_apply, Fin.sum_univ_two]
  rcases mul_eq_zero.mp he with hx | hy
  · exact one_ne_zero (α := ℝ) (congr_fun₂ hx 0 0)
  · exact one_ne_zero (α := ℝ) (congr_fun₂ hy 1 1)

theorem pos_of_real_conic (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ¬ ConicAnisotropic ℝ a b) : 0 < a ∨ 0 < b := by
  by_contra hn
  push Not at hn
  have ha' : (a : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne hn.1 ha
  have hb' : (b : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne hn.2 hb
  apply h
  intro z x y he
  have hx : (a : ℝ) * x^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha'.le (sq_nonneg x)
  have hy : (b : ℝ) * y^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb'.le (sq_nonneg y)
  have hz : z^2 = 0 := by linarith [sq_nonneg z]
  have hx' : x^2 = 0 := (mul_eq_zero.mp (show (a : ℝ) * x^2 = 0 by linarith)).resolve_left ha'.ne
  have hy' : y^2 = 0 := (mul_eq_zero.mp (show (b : ℝ) * y^2 = 0 by linarith)).resolve_left hb'.ne
  exact ⟨sq_eq_zero_iff.mp hz, sq_eq_zero_iff.mp hx', sq_eq_zero_iff.mp hy'⟩

theorem splitting_iff_real_conic (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (Splitting a b) ↔ ¬ ConicAnisotropic ℝ a b := by
  constructor
  · rintro ⟨σ⟩ h
    exact matrices_not_domain (σ.toRingEquiv.isDomain_iff.mp ((domain_iff_conic ℝ a b).mpr h))
  · exact fun h => splitting_of_pos ha hb (pos_of_real_conic ha hb h)

end Selberg.QuaternionOrder
