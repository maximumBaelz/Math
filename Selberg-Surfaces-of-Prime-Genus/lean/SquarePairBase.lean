import RankinRows

/-! A quarter turn pairs equal lengths in the square lattice. Under a
deformation, the sum of their squared lengths is still known exactly. -/

set_option autoImplicit false
noncomputable section
open Real UpperHalfPlane
namespace Fill.Surface.Rankin.SquarePair

open Rows

def rotate : Row ≃ Row where
  toFun v := (-v.2, v.1)
  invFun v := (v.2, -v.1)
  left_inv v := by simp
  right_inv v := by simp

/-- The inverse square of the mean stretch of the two squared lengths. -/
def retention (z : ℍ) : ℝ := (2*z.im / (1 + (z.re^2 + z.im^2)))^2

lemma retention_le_one (z : ℍ) : retention z ≤ 1 := by
  have hy := z.im_pos
  have h : 2*z.im / (1 + (z.re^2 + z.im^2)) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [sq_nonneg (z.im - 1), sq_nonneg z.re]) (by positivity)
  exact pow_le_one₀ (by positivity) h

def len (z : ℍ) (v : Row) : ℝ :=
  ((v.1:ℝ)*z.re + (v.2:ℝ))^2 + ((v.1:ℝ)*z.im)^2

lemma len_pos (z : ℍ) {v : Row} (h : v ≠ 0) : 0 < len z v := by
  unfold len
  by_cases hc : v.1 = 0
  · have hd : v.2 ≠ 0 := fun hd => h (Prod.ext hc hd)
    simp only [hc, Int.cast_zero, zero_mul, zero_add]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast hd)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
      (mul_ne_zero (by exact_mod_cast hc) z.im_pos.ne'))

lemma kernel_len (z : ℍ) (v : Row) : kernel z v = z.im^2/(len z v)^2 := by
  simp [kernel, len, Complex.normSq_apply, pow_two]

lemma len_pair (z : ℍ) (v : Row) :
    len z v + len z (rotate v) = (1 + (z.re^2 + z.im^2)) * len UpperHalfPlane.I v := by
  simp [len, rotate]
  ring

lemma inverse_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    8*y^2/(a+b)^2 ≤ y^2/a^2 + y^2/b^2 := by
  have h : 0 ≤ y^2 * (a-b)^2 * (a^2 + 4*a*b + b^2) := by positivity
  field_simp
  linear_combination h

theorem kernel_pair (z : ℍ) (v : Row) :
    2 * retention z * kernel UpperHalfPlane.I v ≤ kernel z v + kernel z (rotate v) := by
  by_cases hv : v = 0
  · simp [hv, rotate, kernel]
  have hr : rotate v ≠ 0 := by
    intro h
    apply hv
    apply rotate.injective
    simpa [rotate] using h
  rw [kernel_len, kernel_len, kernel_len]
  refine le_trans (le_of_eq ?_) (inverse_pair (len_pos z hv) (len_pos z hr) z.im)
  rw [len_pair, retention]
  have h := len_pos UpperHalfPlane.I hv
  rw [UpperHalfPlane.I_im]
  field_simp
  ring

theorem total_pair (z : ℍ) (v : Row) :
    2 * retention z * total UpperHalfPlane.I v ≤ total z v + total z (rotate v) := by
  have he : IsCoprime (rotate v).1 (rotate v).2 ↔ IsCoprime v.1 v.2 := by
    change IsCoprime (-v.2) v.1 ↔ _
    rw [IsCoprime.neg_left_iff, isCoprime_comm]
  by_cases hc : IsCoprime v.1 v.2
  · simpa only [total, kernel, he, hc, ↓reduceIte] using kernel_pair z v
  · simp [total, he, hc]

end Fill.Surface.Rankin.SquarePair
