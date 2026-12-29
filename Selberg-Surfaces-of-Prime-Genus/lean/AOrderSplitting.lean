import AOrderReal
import Mathlib.Analysis.Real.Sqrt

/-! Explicit real splittings for rational Hilbert symbols of indefinite sign. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
open Matrix

/-- Swapping i and j changes the sign of ij. -/
theorem swapIJ (a b : ℚ) : Nonempty (Extended ℝ a b ≃ₐ[ℝ] Extended ℝ b a) :=
  ⟨{
    toFun x := ⟨x.re, x.imJ, x.imI, -x.imK⟩
    invFun x := ⟨x.re, x.imJ, x.imI, -x.imK⟩
    left_inv x := by ext <;> simp
    right_inv x := by ext <;> simp
    map_mul' x y := by ext <;> simp <;> ring
    map_add' x y := by ext <;> simp [add_comm]
    commutes' c := by ext <;> simp [QuaternionAlgebra.algebraMap_eq] }⟩

set_option maxHeartbeats 800000 in
/-- Send i to diag(t,−t) and j to the matrix with rows (0,b) and (1,0). -/
theorem squareSplit {t b : ℝ} (ht : t ≠ 0) (hb : b ≠ 0) :
    Nonempty (QuaternionAlgebra ℝ (t^2) 0 b ≃ₐ[ℝ] M₂) :=
  ⟨{
    toFun x := !![x.re + t*x.imI, b*(x.imJ + t*x.imK);
                   x.imJ - t*x.imK, x.re - t*x.imI]
    invFun m := ⟨(m 0 0 + m 1 1)/2, (m 0 0 - m 1 1)/(2*t),
      (m 0 1/b + m 1 0)/2, (m 0 1/b - m 1 0)/(2*t)⟩
    left_inv x := by ext <;> simp <;> field_simp <;> ring
    right_inv x := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl] <;> field_simp <;> ring
    map_mul' x y := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    map_add' x y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' c := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [QuaternionAlgebra.algebraMap_eq, Matrix.algebraMap_eq_diagonal] }⟩

theorem splitFirst {a b : ℚ} (ha : 0 < a) (hb : b ≠ 0) : Nonempty (Splitting a b) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h := squareSplit (Real.sqrt_pos.mpr ha').ne' hb'
  rw [Real.sq_sqrt ha'.le] at h
  exact h

theorem splitting_of_pos {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : 0 < a ∨ 0 < b) :
    Nonempty (Splitting a b) := by
  rcases hp with h | h
  · exact splitFirst h hb
  · obtain ⟨σ⟩ := splitFirst h ha
    obtain ⟨τ⟩ := swapIJ a b
    exact ⟨τ.trans σ⟩

end Selberg.QuaternionOrder
