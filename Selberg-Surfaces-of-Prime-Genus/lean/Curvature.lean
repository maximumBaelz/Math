import CurvatureLocal
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology UpperHalfPlane
open scoped ContDiff
namespace Fill.Surface

namespace Liouville

variable {g k : ℂ → ℝ} {z : ℂ}

lemma smooth_line (hg : ContDiffAt ℝ 2 g z) (v : ℂ) :
    ContDiffAt ℝ 2 (g ∘ line z v) 0 := by
  have ht : ContDiffAt ℝ 2 g (line z v 0) := by rwa [line_zero]
  exact ht.comp 0 (line_smooth z v).contDiffAt

private lemma second_sub (hg : ContDiffAt ℝ 2 g z) (hk : ContDiffAt ℝ 2 k z) (v : ℂ) :
    second (fun w => g w - k w) z v = second g z v - second k z v :=
  ((classical_jet (smooth_line hg v)).sub (classical_jet (smooth_line hk v))).second.deriv

private lemma second_affine (hg : ContDiffAt ℝ 2 g z) (a b : ℝ) (v : ℂ) :
    second (fun w => a * g w + b) z v = a * second g z v := by
  have h := (classical_jet (smooth_line hg v)).post (g := fun t => a*t+b) (r := fun _ => a)
    (B := 0) (Eventually.of_forall fun t => by
      simpa using ((hasDerivAt_id' t).const_mul a).add_const b) (hasDerivAt_const _ _)
  simpa only [second, zero_mul, zero_add, Function.comp_def] using h.second.deriv

variable {f : ℂ → ℂ}

private lemma second_add_const (hg : ContDiffAt ℝ 2 g z) (b : ℝ) (v : ℂ) :
    second (fun w => g w + b) z v = second g z v := by
  simpa only [one_mul] using second_affine hg 1 b v

lemma smooth_log_norm (ha : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
    ContDiffAt ℝ 2 (fun w => Real.log ‖f w‖) z :=
  ((ha.contDiffAt.restrict_scalars ℝ).norm ℝ hn).log (norm_ne_zero_iff.mpr hn)

/-- The log norm of a nonvanishing holomorphic function is harmonic. -/
lemma lap_log_norm (ha : AnalyticAt ℂ f z) (hn : f z ≠ 0) (v : ℂ) :
    second (fun w => Real.log ‖f w‖) z v +
      second (fun w => Real.log ‖f w‖) z (v * Complex.I) = 0 := by
  have he : potential 0 f = fun w => 2 * Real.log ‖f w‖ + 0 := by
    funext w
    simp [potential, Real.log_neg_eq_log, Real.log_pow]
  have h := lap_potential ha (c := 0) (by simp [hn]) v
  rw [he, second_affine (smooth_log_norm ha hn), second_affine (smooth_log_norm ha hn)] at h
  simp only [mul_zero, zero_mul, zero_div] at h
  linarith

/-- Log density in coordinates scaled by the constant height `y` of the
chart centre. The scale is held fixed along both axes. -/
def logDensity (f : ℂ → ℂ) (y : ℝ) (w : ℂ) : ℝ :=
  Real.log ‖deriv f w‖ + (Real.log 2 + Real.log y) - potential 1 f w

lemma smooth_density (ha : AnalyticAt ℂ f z) (hb : ‖f z‖ < 1)
    (hn : deriv f z ≠ 0) (y : ℝ) :
    ContDiffAt ℝ 2 (logDensity f y) z := by
  have hd : 0 < 1 - ‖f z‖^2 := by nlinarith [norm_nonneg (f z)]
  exact ((smooth_log_norm ha.deriv hn).add contDiffAt_const).sub
    (smooth_potential ha hd.ne')

lemma lap_density (ha : AnalyticAt ℂ f z) (hb : ‖f z‖ < 1)
    (hn : deriv f z ≠ 0) (y : ℝ) :
    second (logDensity f y) z y + second (logDensity f y) z (y * Complex.I) =
      (2 * ‖deriv f z‖ / (1 - ‖f z‖^2) * y)^2 := by
  have hd : 0 < 1 - ‖f z‖^2 := by nlinarith [norm_nonneg (f z)]
  have h₁ := smooth_log_norm ha.deriv hn
  have h₂ := smooth_potential ha hd.ne'
  have h₃ : ContDiffAt ℝ 2 (fun w => Real.log ‖deriv f w‖ + (Real.log 2 + Real.log y)) z :=
    h₁.add contDiffAt_const
  have hl := lap_potential ha hd.ne' (y:ℂ)
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hl
  unfold logDensity
  rw [second_sub h₃ h₂, second_sub h₃ h₂, second_add_const h₁, second_add_const h₁]
  simp only [mul_pow, div_pow]
  linear_combination lap_log_norm ha.deriv hn (y:ℂ) - hl

variable {F : X → ℝ}

private lemma density_near {u : ℍ} (ha : AnalyticAt ℂ f (u:ℂ)) (hb : ‖f u‖ < 1)
    (hn : deriv f (u:ℂ) ≠ 0) (he : ∀ᶠ w : ℍ in 𝓝 u, Real.exp (-F (pr w)) / w.im =
      2 * ‖deriv f (w:ℂ)‖ / (1 - ‖f w‖^2)) :
    ∀ᶠ w : ℍ in 𝓝 u, -F (pr w) = logDensity f u.im w + (Real.log w.im - Real.log u.im) := by
  have hf : ContinuousAt (fun w : ℍ => f (w:ℂ)) u :=
    ha.continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hd : ContinuousAt (fun w : ℍ => deriv f (w:ℂ)) u :=
    ha.deriv.continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  filter_upwards [he, hf.norm.eventually (gt_mem_nhds hb), hd.eventually_ne hn] with w hw h₁ h₂
  change ‖f w‖ < 1 at h₁
  have hq : 0 < 1 - ‖f w‖^2 := by nlinarith [norm_nonneg (f w)]
  have hp : 0 < ‖deriv f (w:ℂ)‖ := norm_pos_iff.mpr h₂
  have h := congrArg Real.log hw
  rw [Real.log_div (Real.exp_pos _).ne' w.im_pos.ne', Real.log_exp,
    Real.log_div (mul_pos (by norm_num : (0:ℝ) < 2) hp).ne' hq.ne',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at h
  unfold logDensity potential
  linarith

private lemma along_tendsto {u : ℍ} {v : ℂ} {a : ℝ → ℍ}
    (he : (UpperHalfPlane.coe ∘ a) =ᶠ[𝓝 0] line u v) : Tendsto a (𝓝 0) (𝓝 u) := by
  have h := (line_cont u v).tendsto 0
  rw [line_zero] at h
  exact UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr (h.congr' he.symm)

private lemma along_axes (p : X)
    (he : ∀ᶠ w : ℍ in 𝓝 (rep p), -F (pr w) =
      logDensity f (rep p).im w + (Real.log w.im - Real.log (rep p).im)) :
    (relativeX F p =ᶠ[𝓝 0] logDensity f (rep p).im ∘ line (rep p) (rep p).im) ∧
    (relativeY F p =ᶠ[𝓝 0] logDensity f (rep p).im ∘ line (rep p) ((rep p).im * Complex.I)) := by
  let u := rep p
  have hx : (UpperHalfPlane.coe ∘ horiz u) =ᶠ[𝓝 0] line u u.im := by
    refine Eventually.of_forall fun t => ?_
    apply Complex.ext <;> simp [horiz, point, line]
  have hv : ∀ᶠ t : ℝ in 𝓝 0, 0 < u.im + u.im * t := by
    filter_upwards [local_height p] with t ht
    exact lt_trans (by norm_num : (0:ℝ) < 1/2) ht
  have hy : (UpperHalfPlane.coe ∘ vert u) =ᶠ[𝓝 0] line u (u.im * Complex.I) := by
    filter_upwards [hv] with t ht
    apply Complex.ext <;> simp [vert, ht, point, line]
  constructor
  · filter_upwards [(along_tendsto hx).eventually he, hx] with t ht hxt
    change -F (pr (horiz u t)) = logDensity f u.im (line u u.im t)
    rw [ht, ← hxt]
    change logDensity f u.im (horiz u t) + (Real.log u.im - Real.log u.im) = _
    simp
  · filter_upwards [(along_tendsto hy).eventually he, hy, hv] with t ht hyt ht'
    have hm : (vert u t).im = u.im * (1+t) := by
      rw [vert, dite_eq_left ht', mul_add, mul_one]
      rfl
    have hpos : 0 < 1+t := by
      have h := (vert u t).im_pos
      rw [hm] at h
      exact pos_of_mul_pos_right h u.im_pos.le
    change -Real.log (1+t) - F (pr (vert u t)) =
      logDensity f u.im (line u (u.im * Complex.I) t)
    rw [sub_eq_add_neg, ht, hm, Real.log_mul u.im_pos.ne' hpos.ne', ← hyt]
    change -Real.log (1+t) + (logDensity f u.im (vert u t) +
      (Real.log u.im + Real.log (1+t) - Real.log u.im)) = logDensity f u.im (vert u t)
    ring

private lemma chart (p : X) (ha : AnalyticAt ℂ f (rep p:ℂ)) (hb : ‖f (rep p)‖ < 1)
    (hn : deriv f (rep p:ℂ) ≠ 0)
    (he : ∀ᶠ w : ℍ in 𝓝 (rep p), Real.exp (-F (pr w)) / w.im =
      2 * ‖deriv f (w:ℂ)‖ / (1 - ‖f w‖^2)) :
    ContDiffAt ℝ 2 (relativeX F p) 0 ∧ ContDiffAt ℝ 2 (relativeY F p) 0 ∧
      deriv (deriv (relativeX F p)) 0 + deriv (deriv (relativeY F p)) 0 =
        Real.exp (2 * (-F p)) := by
  obtain ⟨hx, hy⟩ := along_axes p (density_near ha hb hn he)
  have hs := smooth_density ha hb hn (rep p).im
  refine ⟨(smooth_line hs _).congr_of_eventuallyEq hx,
    (smooth_line hs _).congr_of_eventuallyEq hy, ?_⟩
  have h := (div_eq_iff (rep p).im_pos.ne').mp he.self_of_nhds
  rw [section_eq] at h
  rw [hx.deriv.deriv.eq_of_nhds, hy.deriv.deriv.eq_of_nhds, two_mul, Real.exp_add, h, ← sq]
  exact lap_density ha hb hn (rep p).im

end Liouville

open Liouville

/-- A locally unramified disk development determines the smoothness and
curvature of the metric on the quotient, even at stabilizer orbits. -/
theorem uniformized_of_developing {N : ℕ} {F : X → ℝ}
    (hl : ∀ z : ℍ, ∃ f : ℂ → ℂ, AnalyticAt ℂ f (z:ℂ) ∧ ‖f z‖ < 1 ∧
      deriv f (z:ℂ) ≠ 0 ∧ ∀ᶠ w : ℍ in 𝓝 z,
        Real.exp (-F (pr w)) / w.im = 2 * ‖deriv f (w:ℂ)‖ / (1 - ‖f w‖^2))
    (he : ∃ σ, Disc.Developing σ ∧
      ∀ z : ℍ, Real.exp (-F (pr z)) / z.im = σ (qcoord N z) * A N * ‖qcoord N z‖) :
    Uniformized N F := by
  have hc (p : X) : ContDiffAt ℝ 2 (relativeX F p) 0 ∧ ContDiffAt ℝ 2 (relativeY F p) 0 ∧
      deriv (deriv (relativeX F p)) 0 + deriv (deriv (relativeY F p)) 0 =
        Real.exp (2 * (-F p)) := by
    obtain ⟨f, ha, hb, hn, hf⟩ := hl (rep p)
    exact chart p ha hb hn hf
  refine ⟨?_, fun p => (hc p).1, fun p => (hc p).2.1, fun p => (hc p).2.2, he⟩
  have hq : IsQuotientMap pr := isQuotientMap_quotient_mk'
  refine hq.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun z => ?_)
  obtain ⟨f, ha, hb, hn, hf⟩ := hl z
  have hd : ContinuousAt (fun w : ℍ => logDensity f z.im w) z :=
    (smooth_density ha hb hn z.im).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hi : ContinuousAt (fun w : ℍ => Real.log w.im - Real.log z.im) z :=
    (UpperHalfPlane.continuous_im.continuousAt.log z.im_pos.ne').sub continuousAt_const
  apply (hd.add hi).neg.congr
  filter_upwards [density_near ha hb hn hf] with w hw
  exact (neg_eq_iff_eq_neg.mp hw).symm

end Fill.Surface
