import RankinValue

/-!
# Three squared lengths in a deformed hexagonal orbit

For each orbit under rotation by sixty degrees, the three normalized
squared lengths (ignoring signs) have elementary symmetric functions
2s and s² + 1. The third symmetric function controls the sum of the
three reciprocal squares. We give a uniform bound, and a sharper
one when the third symmetric function is at most s.
-/

set_option autoImplicit false
noncomputable section
namespace Fill.Surface.Rankin

structure Triple (s x y z : ℝ) : Prop where
  sp : 0 < s
  xp : 0 < x
  yp : 0 < y
  zp : 0 < z
  sum : x+y+z = 2*s
  pairs : x*y+y*z+z*x = s^2+1

namespace Triple
variable {s x y z : ℝ}

lemma cycle (t : Triple s x y z) : Triple s y z x := by
  exact ⟨t.sp,t.yp,t.zp,t.xp,by linarith [t.sum],by linarith [t.pairs]⟩

lemma centered (t : Triple s x y z) :
    4 * (s^2 - 3) - (3*x-2*s)^2 = 3 * (y-z)^2 := by
  linear_combination (-3 * (x+y+z+2*s) - 6*x) * t.sum + 12 * t.pairs

lemma distance (t : Triple s x y z) : 0 ≤ s^2-3 := by
  nlinarith [t.centered,sq_nonneg (3*x-2*s),sq_nonneg (y-z)]

lemma large_root (t : Triple s x y z) {r : ℝ} (hr : r^2 = s^2-3) (hr0 : 0 ≤ r) :
    0 ≤ 2*(s+r)-3*x := by
  have h : (3*x-2*s)^2 ≤ (2*r)^2 := by nlinarith [t.centered,sq_nonneg (y-z)]
  have := le_of_sq_le_sq h (by positivity)
  linarith

lemma product (t : Triple s x y z) {r : ℝ} (hr : r^2 = s^2-3) (hr0 : 0 ≤ r) :
    x*y*z ≤ 2*(s^3+9*s+r^3)/27 := by
  have h := mul_nonneg (mul_nonneg (t.large_root hr hr0) (t.cycle.large_root hr hr0))
    (t.cycle.cycle.large_root hr hr0)
  have he : (2*(s+r)-3*x)*(2*(s+r)-3*y)*(2*(s+r)-3*z) =
      2*(s^3+9*s+r^3)-27*x*y*z := by
    linear_combination (-12*(s+r)^2) * t.sum + 18*(s+r) * t.pairs + 6*r * hr
  linarith

lemma compare (t : Triple s x y z) {p c : ℝ} (hp : x*y*z ≤ p)
    (h : c*p^2 + 4*s*p ≤ (s^2+1)^2) :
    c ≤ 1/x^2 + 1/y^2 + 1/z^2 := by
  have hx := t.xp
  have hy := t.yp
  have hz := t.zp
  have hs := t.sp
  by_cases hc : 0 ≤ c
  · have hl : c*(x*y*z)^2 + 4*s*(x*y*z) ≤ (s^2+1)^2 :=
      le_trans (by gcongr) h
    rw [← t.pairs] at hl
    have he : (x*y+y*z+z*x)^2 = y^2*z^2+x^2*z^2+x^2*y^2 + 4*s*(x*y*z) := by
      linear_combination 2*x*y*z * t.sum
    rw [he] at hl
    calc
      _ ≤ (y^2*z^2+x^2*z^2+x^2*y^2) / (x*y*z)^2 :=
        (le_div_iff₀ (by positivity)).mpr (le_of_add_le_add_right hl)
      _ = _ := by field_simp
  · exact (le_of_not_ge hc).trans (by positivity)

lemma near (t : Triple s x y z) (h : s ≤ 2) :
    9/4 ≤ 1/x^2 + 1/y^2 + 1/z^2 := by
  let r := Real.sqrt (s^2-3)
  have hr : r^2 = s^2-3 := Real.sq_sqrt t.distance
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs := t.sp
  have hs1 : 1 ≤ s := by nlinarith [t.distance]
  have hr1 : r ≤ s-1 := le_of_sq_le_sq (by nlinarith) (by linarith)
  have hr3 : r^3 ≤ (s^2-3)*(s-1) := by
    rw [← hr, pow_succ]
    exact mul_le_mul_of_nonneg_left hr1 (sq_nonneg _)
  let p := 2*(s^3+9*s+(s^2-3)*(s-1))/27
  apply t.compare (p := p) ((t.product hr hr0).trans (by unfold p; linarith))
  have he : (s^2+1)^2 - (9/4*p^2 + 4*s*p) =
      4*(2-s)*(s^2-3)*(s^3+s^2+3*(s-1))/81 := by unfold p; ring
  rw [← sub_nonneg, he]
  have hd := t.distance
  have hx := sub_nonneg.mpr h
  have h1 := sub_nonneg.mpr hs1
  positivity

lemma far (t : Triple s x y z) (h : 2 ≤ s) :
    9/4 - 4*(s-2) ≤ 1/x^2 + 1/y^2 + 1/z^2 := by
  let r := Real.sqrt (s^2-3)
  have hr : r^2 = s^2-3 := Real.sq_sqrt t.distance
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 ≤ r := by nlinarith
  have hr3 : r^3 ≤ (s^2-3)^2 := by
    rw [← hr]
    nlinarith [mul_le_mul_of_nonneg_left hr1 (show 0 ≤ r^3 by positivity)]
  let p := 2*(s^3+9*s+(s^2-3)^2)/27
  apply t.compare (p := p) ((t.product hr hr0).trans (by unfold p; linarith))
  let u := s-2
  have hu : 0 ≤ u := sub_nonneg.mpr h
  have he : (s^2+1)^2 - ((9/4 - 4*(s-2))*p^2 + 4*s*p) =
      u*(16*u^8 + 279*u^7 + 1902*u^6 + 6679*u^5 + 13806*u^4 +
        18033*u^3 + 14050*u^2 + 8145*u + 8370)/729 := by unfold p u; ring
  rw [← sub_nonneg,he]
  positivity

lemma short (t : Triple s x y z) (hp : x*y*z ≤ s) (h : 2 ≤ s) :
    9/4 + 3*(s-2) ≤ 1/x^2 + 1/y^2 + 1/z^2 := by
  apply t.compare hp
  let u := s-2
  have hu : 0 ≤ u := sub_nonneg.mpr h
  have he : (s^2+1)^2 - ((9/4 + 3*(s-2))*s^2 + 4*s*s) =
      u*(4*u^3 + 20*u^2 + 31*u + 12)/4 := by unfold u; ring
  rw [← sub_nonneg,he]
  positivity

end Triple
end Fill.Surface.Rankin
