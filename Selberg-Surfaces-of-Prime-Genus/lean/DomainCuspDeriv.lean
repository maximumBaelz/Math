import Atlas
import CuspEdgeGradient

/-! A smooth extension across each cusp controls both normalized directional
derivatives on all the tiles of a principal congruence domain. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set UpperHalfPlane MeasureTheory Q Filter Topology Metric Real
open scoped ContDiff

namespace CuspDerivative

private def action (g : G) (w : ℂ) : ℂ := ↑(g • ofComplex w : ℍ)
private def chart (N : ℕ) (g : G) := qmap N ∘ action g

private lemma action_value (g : G) (z : ℍ) : action g z = ↑(g • z : ℍ) := by
  rw [action, ofComplex_apply]

private lemma action_deriv (g : G) (z : ℍ) :
    HasDerivAt (action g) (1 / denom (g.mapGL ℝ) z ^ 2) (z : ℂ) := by
  have h : (g.mapGL ℝ).val.det = 1 := by
    change ((g.mapGL ℝ).det : ℝ) = 1
    rw [Matrix.SpecialLinearGroup.det_mapGL]
    rfl
  have hd := (hasStrictDerivAt_smul (g := g.mapGL ℝ)
    (by rw [h]; norm_num) z).hasDerivAt
  rw [h, Complex.ofReal_one] at hd
  exact hd

private lemma action_scale (g : G) (z : ℍ) :
    ‖deriv (action g) z‖ * z.im = (g • z : ℍ).im := by
  rw [(action_deriv g z).deriv,norm_div,norm_one,norm_pow,
    one_div,inv_mul_eq_div,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq]
  rfl

private lemma chart_value (N : ℕ) (g : G) (z : ℍ) : chart N g z = qcoord N (g • z) := by
  rw [chart,Function.comp_apply,action_value]
  rfl

private lemma chart_deriv (N : ℕ) (g : G) (z : ℍ) :
    HasDerivAt (chart N g) (deriv (qmap N) (↑(g • z : ℍ) : ℂ) * deriv (action g) z) (z : ℂ) :=
  ((qmap_deriv N _).differentiableAt.hasDerivAt).comp_of_eq _
    (action_deriv g z).differentiableAt.hasDerivAt (action_value g z).symm

/-- The derivative from a hyperbolic unit vector into the Euclidean disk
has norm t exp(−t), where t is the scaled height. -/
private lemma chart_bound {N : ℕ} (hn : 0 < N) (g : G) (z : ℍ) (v : ℂ) (hv : ‖v‖ = z.im) :
    ‖fderiv ℝ (chart N g) z v‖ ≤ 1 := by
  have hd := chart_deriv N g z
  rw [hd.differentiableAt.fderiv_restrictScalars ℝ,hd.hasFDerivAt.fderiv]
  change ‖v * (deriv (qmap N) (↑(g • z : ℍ) : ℂ) * deriv (action g) z)‖ ≤ 1
  rw [norm_mul,hv,mul_comm,norm_mul,mul_assoc,action_scale,qmap_deriv_norm hn,q_norm]
  let t := A N * (g • z : ℍ).im
  have he : t * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos t)]
    linarith [Real.add_one_le_exp t]
  exact le_trans (le_of_eq (by unfold t; ring)) he

private lemma grad_bound {u : ℍ → ℝ} {z : ℍ} {k : ℂ → ℝ} (he : ∀ w : ℍ, k w = u w)
    (hd : DifferentiableAt ℝ k (z:ℂ)) {B : ℝ}
    (hb : ∀ v : ℂ, ‖v‖ = z.im → ‖fderiv ℝ k z v‖ ≤ B) :
    ‖grad coords u z‖ ≤ B^2 + B^2 := by
  have line (v : ℂ) : HasDerivAt (fun t : ℝ => k ((z:ℂ)+t • v)) (fderiv ℝ k z v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => (z:ℂ)+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (z:ℂ)
    have hm : HasFDerivAt k (fderiv ℝ k z) ((z:ℂ)+(0:ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact hm.comp_hasDerivAt 0 hl
  have dx : HasDerivAt (u ∘ (coords z).x) (fderiv ℝ k z (z.im:ℂ)) 0 := by
    apply (line _).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    change u (horiz z t) = _
    rw [← he]
    congr 1
    apply Complex.ext <;> simp [horiz,point,mul_comm]
  have dy : HasDerivAt (u ∘ (coords z).y) (fderiv ℝ k z ((z.im:ℂ)*Complex.I)) 0 := by
    apply (line _).congr_of_eventuallyEq
    have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < z.im+z.im*t :=
      (show Continuous (fun t : ℝ => z.im+z.im*t) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using z.im_pos))
    filter_upwards [ht] with t ht
    change u (vert z t) = _
    rw [← he]
    congr 1
    simp only [vert,ht,↓reduceDIte]
    apply Complex.ext <;> simp [point,mul_comm]
  have sq_bound (v : ℂ) (hv : ‖v‖ = z.im) : (fderiv ℝ k z v)^2 ≤ B^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hb v hv) 2
  have hx : ‖(z.im:ℂ)‖ = z.im := Complex.norm_of_nonneg z.im_pos.le
  rw [grad,dx.deriv,dy.deriv,Real.norm_of_nonneg (by positivity)]
  exact add_le_add (sq_bound _ hx) (sq_bound _ (by rw [norm_mul,hx,Complex.norm_I,mul_one]))

lemma tile_bound {N : ℕ} (hn : 0 < N) {u : ℍ → ℝ} (hu : u ∈ filledTests N)
    (q : Sheets N) : ∃ B : ℝ, ∀ z ∈ tile q, ‖grad coords u z‖ ≤ B := by
  obtain ⟨f,hf,he⟩ := hu.2 q.out⁻¹
  let r := Real.exp (-(A N/2))
  have ha := A_pos hn
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : ContinuousOn (fderiv ℝ f) (ball 0 1) :=
    fun _ hw => ((hf.contDiffAt (isOpen_ball.mem_nhds hw)).continuousAt_fderiv
      (by simp)).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
      (hc.mono (closedBall_subset_ball hr))
  have heq (w : ℍ) : (f ∘ chart N q.out) w = u w := by
    rw [Function.comp_apply,chart_value,← he,inv_smul_smul]
  refine ⟨B^2+B^2,fun z hz => ?_⟩
  have hw : chart N q.out z ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right,chart_value,q_norm]
    have ht := mul_lt_mul_of_pos_left (height (z := q.out • z) hz) ha
    exact Real.exp_le_exp.mpr (by linarith)
  have hd := (chart_deriv N q.out z).differentiableAt.restrictScalars ℝ
  have hf' := (hf.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr hw))).differentiableAt
    (by simp)
  apply grad_bound heq (hf'.comp _ hd)
  intro v hv
  rw [fderiv_comp _ hf' hd,ContinuousLinearMap.comp_apply]
  simpa only [mul_one] using (fderiv ℝ f (chart N q.out z)).le_of_opNorm_le_of_le
    (hB _ hw) (chart_bound hn q.out z v hv)

end CuspDerivative

/-- Every smooth filled test has finite Dirichlet energy on the punctured surface. -/
theorem filled_grad_integrable {N : ℕ} [NeZero N] {u : ℍ → ℝ} (hu : u ∈ filledTests N) :
    Integrable (grad coords u) (area N) := by
  choose b hb using CuspDerivative.tile_bound (Nat.pos_of_ne_zero (NeZero.ne N)) hu
  obtain ⟨B,hB⟩ := Finite.exists_le b
  apply (integrable_const (μ := area N) B).mono' (Edge.frame_data hu.1).2.2.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_region N)] with z hz
  obtain ⟨q,hq⟩ := mem_iUnion.mp hz
  exact (hb q z hq).trans (hB q)

end Fill.Surface
