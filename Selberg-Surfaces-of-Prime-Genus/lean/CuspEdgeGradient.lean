import CuspEdgeHeight

/-! The pointwise Rayleigh bound before subtracting the mean. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology UpperHalfPlane ModularGroup CongruenceSubgroup
open scoped ContDiff
namespace Fill.Surface.Edge
open Q

theorem frame_data {N : ℕ} {u : ℍ → ℝ} (ht : u ∈ tests N) :
    (∀ z, DifferentiableAt ℝ (u ∘ (coords z).x) 0) ∧
    (∀ z, DifferentiableAt ℝ (u ∘ (coords z).y) 0) ∧ Continuous (grad coords u) := by
  obtain ⟨⟨f, hf, he⟩, _⟩ := ht
  have hs (z : ℍ) : ContDiffAt ℝ ∞ f (z:ℂ) :=
    hf.contDiffAt (Lift.openH.mem_nhds (show (z:ℂ) ∈ Lift.H from z.im_pos))
  have line (z : ℍ) (v : ℂ) :
      HasDerivAt (fun t : ℝ => f ((z:ℂ)+t • v)) (fderiv ℝ f z v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => (z:ℂ)+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (z:ℂ)
    have hd : HasFDerivAt f (fderiv ℝ f z) ((z:ℂ)+(0:ℝ) • v) := by
      simpa using ((hs z).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hl
  have dx (z : ℍ) : HasDerivAt (u ∘ (coords z).x) (fderiv ℝ f z (z.im : ℂ)) 0 := by
    apply (line z _).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    change u (horiz z t) = _
    rw [← he]
    congr 1
    apply Complex.ext <;> simp [horiz,point,mul_comm]
  have dy (z : ℍ) :
      HasDerivAt (u ∘ (coords z).y) (fderiv ℝ f z ((z.im : ℂ)*Complex.I)) 0 := by
    apply (line z _).congr_of_eventuallyEq
    have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < z.im+z.im*t :=
      (show Continuous (fun t : ℝ => z.im+z.im*t) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using z.im_pos))
    filter_upwards [ht] with t ht'
    change u (vert z t) = _
    rw [← he]
    congr 1
    simp only [vert,ht',↓reduceDIte]
    apply Complex.ext <;> simp [point,mul_comm]
  refine ⟨fun z => (dx z).differentiableAt, fun z => (dy z).differentiableAt, ?_⟩
  unfold grad
  simp_rw [(dx _).deriv, (dy _).deriv]
  have hc : Continuous (fun z : ℍ => fderiv ℝ f (z:ℂ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((hs z).continuousAt_fderiv (by simp)).comp continuous_coe.continuousAt
  exact ((hc.clm_apply (by fun_prop)).pow 2).add ((hc.clm_apply (by fun_prop)).pow 2)

private theorem vertical (s : ℝ) (z : ℍ) (hz : 1/2 < z.im) :
    HasDerivAt (trial s ∘ (coords z).y)
      (Witness.step z.im * z.im * s * ramp z.im ^ (s-1)) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => z.im+z.im*t) z.im 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul z.im).const_add z.im
  have h₂ := (slope z.im).comp_of_eq 0 h₁ (by simp)
  have hr : 0 < ramp z.im := z.im_pos.trans_le (ramp_lower z.im_pos)
  have h₃ := h₂.rpow_const (p := s) (Or.inl (by simpa using hr.ne'))
  simp only [Function.comp_apply, mul_zero, add_zero] at h₃
  apply h₃.congr_of_eventuallyEq
  have ht : ∀ᶠ t : ℝ in 𝓝 0, 1/2 < z.im+z.im*t :=
    (show Continuous (fun t : ℝ => z.im+z.im*t) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using hz))
  filter_upwards [ht] with t ht'
  have hp : 0 < z.im+z.im*t := by linarith
  have he : (vert z t).im = z.im+z.im*t := by simp only [vert, hp, ↓reduceDIte]; rfl
  change H (vert z t) ^ s = _
  rw [H_high _ (by rwa [he]), he]

private theorem high_bound {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (z : ℍ)
    (hz : 1/2 < z.im) : grad coords (trial s) z ≤ 1/4 * (trial s z)^2 := by
  have dx : HasDerivAt (trial s ∘ (coords z).x) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (ramp z.im ^ s)).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    change H (horiz z t) ^ s = _
    rw [H_high _ (show 1/2 < (horiz z t).im from hz)]
    rfl
  have hr := ramp_lower z.im_pos
  have hp := z.im_pos.trans_le hr
  have hh := Real.rpow_pos_of_pos hp s
  have hn : 0 ≤ Witness.step z.im := Real.smoothTransition.nonneg _
  have hu : Witness.step z.im ≤ 1 := Real.smoothTransition.le_one _
  have h₀ := z.im_pos
  rw [grad, dx.deriv, (vertical s z hz).deriv, zero_pow (by decide : 2 ≠ 0), zero_add,
    trial, H_high z hz, Real.rpow_sub_one hp.ne', ← mul_div_assoc]
  have hb : Witness.step z.im * z.im * s * ramp z.im ^ s / ramp z.im ≤
      (1/2) * ramp z.im ^ s := by
    rw [div_le_iff₀ hp]
    calc
      _ ≤ 1 * ramp z.im * (1/2) * ramp z.im ^ s := by gcongr
      _ = _ := by ring
  exact (pow_le_pow_left₀ (by positivity) hb 2).trans_eq (by ring)

/-- Reduction to the usual fundamental region does not change the squared
hyperbolic gradient. Thus the one-variable derivative bound holds everywhere. -/
theorem grad_bound {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (z : ℍ) :
    grad coords (trial s) z ≤ 1/4 * (trial s z)^2 := by
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  have h := high_bound hs hs' _ (height hg)
  rwa [grad_invariant (trial_test s 1) g (mem_Gamma_one g), trial_invariant] at h

end Fill.Surface.Edge
