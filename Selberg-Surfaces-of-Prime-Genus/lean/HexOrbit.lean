import RankinValue
set_option autoImplicit false
noncomputable section
open Real Set UpperHalfPlane
namespace Fill.Surface.Rankin

private theorem det_identity (a b c p s r : ℝ)
    (hp : p = a+b+c) (hs : s = a*b+b*c+c*a) (hr : r = a*b*c) :
    p^2*s^2 - 4*s^3 - 4*p^3*r - 27*r^2 + 18*p*s*r =
      ((a-b)*(b-c)*(c-a))^2 := by
  rw [hp,hs,hr]
  ring

/-- A three-vector inequality for a superbase with fixed oriented area.
Here p is the sum of the squared lengths divided by the parallelogram area. -/
theorem inverse_squares {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 4*(a*b+b*c+c*a) = (a+b+c)^2 + 4) (hu : a+b+c ≤ 4) :
    9/4 ≤ 1/a^2 + 1/b^2 + 1/c^2 := by
  let p := a+b+c
  let r := a*b*c
  have hp : 0 < p := by unfold p; positivity
  have hr : 0 < r := by unfold r; positivity
  have hs : a*b+b*c+c*a = (p^2+4)/4 := by unfold p; linarith
  have hl : 12 ≤ p^2 := by
    unfold p
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have hh : p^2 ≤ 16 := by change p ≤ 4 at hu; nlinarith
  have hd := det_identity a b c p ((p^2+4)/4) r rfl hs.symm rfl
  have ed : (108*r-p^3-36*p)^2 ≤ (p^2-12)^3 := by
    have eq : (p^2-12)^3 - (108*r-p^3-36*p)^2 = 432*((a-b)*(b-c)*(c-a))^2 := by
      linear_combination 432*hd
    linarith [sq_nonneg ((a-b)*(b-c)*(c-a))]
  have ht : 108*r-p^3-36*p ≤ p/2*(p^2-12) := by
    have hs' : (p^2-12)^3 ≤ (p/2*(p^2-12))^2 := by
      linarith [mul_nonneg (show 0 ≤ 16-p^2 by linarith) (sq_nonneg (p^2-12))]
    have h0 := mul_nonneg (by positivity : 0 ≤ p/2) (sub_nonneg.mpr hl)
    nlinarith [ed.trans hs']
  let m := p*(p^2+20)/72
  have hm : r ≤ m := by unfold m; linarith
  have hend : 9*m^2+8*p*m ≤ 4*((p^2+4)/4)^2 := by
    unfold m
    linarith [mul_nonneg (sq_nonneg (p^2-12)) (sub_nonneg.mpr hh)]
  have hfinal : 9*r^2+8*p*r ≤ 4*((p^2+4)/4)^2 := by
    linarith [pow_le_pow_left₀ hr.le hm 2,mul_le_mul_of_nonneg_left hm hp.le]
  rw [← hs] at hfinal
  unfold r p at hfinal
  field_simp
  linarith

end Fill.Surface.Rankin

