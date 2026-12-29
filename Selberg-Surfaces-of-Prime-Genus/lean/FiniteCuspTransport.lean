import FiniteCuspBase
import SlashPull

/-! Move the estimate at i to an arbitrary centre and integrate along line segments. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Lift.Slash

open UpperHalfPlane
open scoped MatrixGroups Laplacian ContDiff
variable {μ C B : ℝ} {f : Form}

private def centre (p : ℍ) (t : ℂ) : ℂ := (p.im : ℂ) * t + p.re

private def centred (p z : ℍ) : ℍ :=
  ⟨centre p z, by simp [centre]; exact mul_pos p.im_pos z.im_pos⟩

private theorem centred_im (p z : ℍ) : (centred p z).im = p.im * z.im := by
  change (centre p z).im = _
  simp [centre]

private theorem centre_I (p : ℍ) : centre p I = (p : ℂ) := by
  apply Complex.ext <;> simp [centre]

private theorem centre_deriv (p z : ℍ) : HasDerivAt (centre p) (p.im : ℂ) (z : ℂ) := by
  unfold centre
  simpa using ((hasDerivAt_id' (z : ℂ)).const_mul (p.im : ℂ)).add_const (p.re : ℂ)

private theorem centre_eigen (p : ℍ) (hs : smooth f) (he : eigen f μ) :
    eigen (f ∘ centre p) μ := by
  intro z
  have hf : ContDiffAt ℝ 2 f (centre p z) :=
    (hs.contDiffAt (openH.mem_nhds (show centre p z ∈ H from (centred p z).im_pos))).of_le
      (by simp)
  have ha : AnalyticAt ℂ (centre p) (z : ℂ) := by unfold centre; fun_prop
  rw [hol_laplace hf ha (centre_deriv p z), Function.comp_apply, Complex.normSq_ofReal]
  change -((z.im : ℂ)^2) * (↑(p.im * p.im) * Δ f (centred p z)) =
    (μ : ℂ) * f (centred p z)
  rw [← he (centred p z), centred_im, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private theorem centre_fderiv (p : ℍ) (hs : smooth f) :
    fderiv ℝ (f ∘ centre p) (I : ℂ) = p.im • fderiv ℝ f (p : ℂ) := by
  have hd := centre_deriv p I
  have du (v : ℂ) : fderiv ℝ (centre p) (I : ℂ) v = v * (p.im : ℂ) := by
    rw [hd.differentiableAt.fderiv_restrictScalars ℝ, hd.hasFDerivAt.fderiv]
    rfl
  have hf : DifferentiableAt ℝ f (centre p I) := by
    rw [centre_I]
    exact (hs.contDiffAt (openH.mem_nhds (show (p : ℂ) ∈ H from p.im_pos))).differentiableAt
      (by simp)
  rw [fderiv_comp _ hf (hd.differentiableAt.restrictScalars ℝ), centre_I]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, du, smul_apply, ← map_smul,
    Complex.real_smul, mul_comm]

/-- Scale-invariant first derivative estimate for bounded eigenfunctions. -/
structure GradientControl (μ C : ℝ) : Prop where
  pos : 0 < C
  bound : ∀ (f : Form) (B : ℝ), smooth f → eigen f μ →
    (∀ z : ℍ, ‖f z‖ ≤ B) → ∀ z : ℍ, ‖fderiv ℝ f (z : ℂ)‖ ≤ C * B / z.im

theorem GradientAtI.transport (h : GradientAtI μ) : ∃ C, GradientControl μ C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro f B hs he hb p
  have sm : smooth (f ∘ centre p) := by
    apply ContDiffOn.comp hs (by unfold centre; fun_prop)
    exact fun t ht => (centred p ⟨t,ht⟩).im_pos
  have bd := h _ B sm (centre_eigen p hs he) (fun z => hb (centred p z))
  rw [centre_fderiv p hs, norm_smul, Real.norm_of_nonneg p.im_pos.le] at bd
  exact (le_div_iff₀ p.im_pos).mpr (by rwa [mul_comm])

/-- Uniform control on any horizontal half-plane after a modular substitution. -/
theorem GradientControl.lipschitz (h : GradientControl μ C) (hs : smooth f)
    (he : eigen f μ) (hb : ∀ z : ℍ, ‖f z‖ ≤ B) (g : SL(2,ℤ))
    {a : ℝ} (ha : 0 < a) {z w : ℍ} (hz : a ≤ z.im) (hw : a ≤ w.im) :
    ‖f (g • z : ℍ) - f (g • w : ℍ)‖ ≤ C * B / a * ‖(z : ℂ) - w‖ := by
  have hB := (norm_nonneg _).trans (hb I)
  have hsm := smooth_pull g hs
  have hbd : ∀ z : ℍ, ‖(f ∘ mob g) z‖ ≤ B := by
    intro z
    rw [Function.comp_apply, mob_eq]
    exact hb _
  let U := {v : ℂ | a ≤ v.im}
  have hU : Convex ℝ U := convex_halfSpace_ge Complex.imCLM.isLinear a
  have sub : U ⊆ H := fun _ hx => ha.trans_le hx
  have hd : ∀ v ∈ U, DifferentiableAt ℝ (f ∘ mob g) v := fun _ hv =>
    (hsm.contDiffAt (openH.mem_nhds (sub hv))).differentiableAt (by simp)
  have hk : ∀ v ∈ U, ‖fderiv ℝ (f ∘ mob g) v‖ ≤ C * B / a := by
    intro v hv
    exact (h.bound _ _ hsm (eigen_pull g hs he) hbd ⟨v,sub hv⟩).trans
      (div_le_div_of_nonneg_left (mul_nonneg h.pos.le hB) ha hv)
  have hi := hU.norm_image_sub_le_of_norm_fderiv_le hd hk
    (show (w : ℂ) ∈ U from hw) (show (z : ℂ) ∈ U from hz)
  simpa only [Function.comp_apply, mob_eq] using hi

end Fill.Lift.Slash
