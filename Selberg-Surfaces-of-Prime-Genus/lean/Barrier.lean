import Profile
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

/-! A radial upper barrier in the variable t = a * √E. -/

def bump (s t : ℝ) := s + t + t/(1+t)
def slope (t : ℝ) := 1 + 1/(1+t)^2
def bend (t : ℝ) := 2/(1+t)^3
def cap (L s t : ℝ) := h t + L * bump s t

def radial (t e u v : ℝ) := (1-e)*t^2*v + e*t*u

theorem lower_op {t : ℝ} (ht : 0 < t) (e : ℝ) :
    radial t e (d t) (dd t) = b (h t) + e * err t := by
  unfold radial err
  linear_combination (1-e) * ode ht

theorem bump_deriv (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bump s) (slope t) t := by
  have u := hasDerivAt_id' t
  unfold bump slope
  convert (u.const_add s).fun_add (u.fun_div (u.const_add 1) (by dsimp; positivity)) using 1
  ring

theorem slope_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt slope (-bend t) t := by
  have u := (hasDerivAt_id' t).const_add 1
  unfold slope bend
  convert (((hasDerivAt_const t (1:ℝ)).fun_div (u.pow 2)
    (by change (1+t)^2 ≠ 0; positivity)).const_add 1) using 1
  norm_num
  field_simp

theorem slope_le {t : ℝ} (ht : 0 < t) : slope t ≤ 2 := by
  have h1 : 1 ≤ (1+t)^2 := by nlinarith
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) h1
  unfold slope
  linarith

theorem deep_bend {t : ℝ} (ht : 1 ≤ t) : 1/(4*t) ≤ t^2 * bend t := by
  have ht0 : 0 < t := by linarith
  have h1 : (1+t)^3 ≤ (2*t)^3 := by gcongr; linarith
  unfold bend
  field_simp
  linarith

/-- The bounds at the top of the cusp use only the curvature of the correction. -/
theorem far_bound {L t e : ℝ} (ht : 1 ≤ t) (he : 0 ≤ e)
    (hL : 0 ≤ L) (hL1 : L ≤ 1/4) (hdec : e*t^3 ≤ L/32) :
    e * err t + L*e*t*slope t ≤ L*(1-e)*t^2*bend t := by
  have ht0 : 0 < t := by linarith
  have he1 : e ≤ 1/2 := by
    have hu : 1^3 ≤ t^3 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hu he]
  have hleft : e * err t + L*e*t*slope t ≤ 2*e*t := by
    have hu := mul_le_mul_of_nonneg_left (err_large ht0) he
    have hv := mul_le_mul_of_nonneg_left (slope_le ht0) (show 0 ≤ L*e*t by positivity)
    linarith [mul_le_mul_of_nonneg_right hL1 (show 0 ≤ e*t by positivity),
      show 0 ≤ e*t by positivity]
  have hmid : 2*e*t ≤ L/(8*t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ e*t^2 by positivity)]
  apply hleft.trans (hmid.trans _)
  calc
    L/(8*t) = L*(1/2)*(1/(4*t)) := by ring
    _ ≤ L*(1-e)*(t^2*bend t) := by
      apply mul_le_mul _ (deep_bend ht) (by positivity) (mul_nonneg hL (by linarith))
      exact mul_le_mul_of_nonneg_left (by linarith) hL
    _ = _ := by ring

theorem bump_small {L s t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : s ≤ 1)
    (hL : 0 ≤ L) (hL1 : L ≤ 1/4) : L * bump s t ≤ 1 := by
  have hq : t/(1+t) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left (show bump s t ≤ 3 by unfold bump; linarith) hL).trans
    (by linarith)

/-- Away from the deep cusp, the increase in b controls the error. -/
theorem near_bound {L s t e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (he : 0 ≤ e)
    (hL : 0 ≤ L) (hL1 : L ≤ 1/4) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hdec : e*t^3 ≤ L/32) (hloc : e*t ≤ s/16) :
    e * err t + L*e*t*slope t ≤ b (cap L s t) - b (h t) := by
  have hv := b_gain ht ht1 (show 0 ≤ L*bump s t by unfold bump; positivity)
    (bump_small ht ht1 hs1 hL hL1)
  refine le_trans ?_ hv
  have hb : s + t ≤ bump s t := le_add_of_nonneg_right (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (err_small ht) he
  have h2 := mul_le_mul_of_nonneg_right hdec ht.le
  have h3 := mul_le_mul_of_nonneg_left (slope_le ht) (show 0 ≤ L*e*t by positivity)
  have h4 := mul_le_mul_of_nonneg_left hloc hL
  linarith [mul_le_mul_of_nonneg_left hb hL, mul_nonneg hL hs, mul_nonneg hL ht.le]

theorem cap_op {L s t e : ℝ} (ht : 0 < t) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hL : 0 ≤ L) (hL1 : L ≤ 1/4) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hdec : e*t^3 ≤ L/32) (hloc : e*t ≤ s/16) :
    radial t e (d t+L*slope t) (dd t-L*bend t) ≤ b (cap L s t) := by
  have hid : radial t e (d t+L*slope t) (dd t-L*bend t) =
      b (h t) + (e*err t + L*e*t*slope t) - L*(1-e)*t^2*bend t := by
    have hx := lower_op ht e
    unfold radial at *
    linear_combination hx
  rw [hid]
  rcases le_total t 1 with h1 | h1
  · have hc : 0 ≤ L*(1-e)*t^2*bend t := by
      have := sub_nonneg.mpr he1
      unfold bend
      positivity
    linarith [near_bound ht h1 he hL hL1 hs hs1 hdec hloc]
  · have hcap : h t ≤ cap L s t := le_add_of_nonneg_right (by unfold bump; positivity)
    linarith [far_bound h1 he hL hL1 hdec, b_mono.monotone hcap]

end Fill

