import Domain
import Forms

/-! Invariance of the Dirichlet integrand for the actual test class. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open UpperHalfPlane hiding I
open MeasureTheory CongruenceSubgroup Filter Topology Q
open scoped ContDiff
open Complex (I)

private theorem pair_scale (L : ℂ →L[ℝ] ℝ) (v : ℂ) :
    L v ^ 2 + L (v*I) ^ 2 = Complex.normSq v * (L 1 ^ 2 + L I ^ 2) := by
  have h (x : ℂ) : L x = x.re * L 1 + x.im * L I := by
    have he : x.re • (1:ℂ) + x.im • I = x := by simp [Complex.real_smul]
    exact (congrArg L he).symm.trans (by rw [map_add,map_smul,map_smul]; rfl)
  rw [h v,h (v*I),Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

private theorem grad_formula {u : ℍ → ℝ} {f : ℂ → ℝ} (he : ∀ z : ℍ, f z = u z)
    (z : ℍ) (hf : DifferentiableAt ℝ f (z:ℂ)) :
    grad coords u z = z.im^2 * (fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z I ^ 2) := by
  have line (v : ℂ) : HasDerivAt (fun t : ℝ => f ((z:ℂ)+t • v)) (fderiv ℝ f z v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => (z:ℂ)+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (z:ℂ)
    have hd : HasFDerivAt f (fderiv ℝ f z) ((z:ℂ)+(0:ℝ) • v) := by
      simpa using hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hl
  have dx : HasDerivAt (u ∘ (coords z).x) (fderiv ℝ f z (z.im:ℂ)) 0 := by
    apply (line _).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    change u (horiz z t) = _
    rw [← he]
    congr 1
    apply Complex.ext <;> simp [horiz,point,mul_comm]
  have dy : HasDerivAt (u ∘ (coords z).y) (fderiv ℝ f z ((z.im:ℂ)*I)) 0 := by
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
  rw [grad,dx.deriv,dy.deriv,pair_scale,Complex.normSq_ofReal,pow_two z.im]

/-- The squared norm of the differential in the hyperbolic metric descends
to the quotient. The Möbius derivative rotates and rescales both axes. -/
theorem grad_invariant {N : ℕ} {u : ℍ → ℝ} (hu : u ∈ tests N) (g : G)
    (hg : g ∈ Gamma N) (z : ℍ) : grad coords u (g • z) = grad coords u z := by
  obtain ⟨⟨f,hf,he⟩,hi⟩ := hu
  have smooth (w : ℍ) : DifferentiableAt ℝ f (w:ℂ) :=
    (hf.contDiffAt (Lift.openH.mem_nhds (show (w:ℂ) ∈ Lift.H from w.im_pos))).differentiableAt
      (by simp)
  let m : ℂ → ℂ := fun t => ((g • ofComplex t : ℍ) : ℂ)
  let c : ℂ := (denom (g.mapGL ℝ) z ^ 2)⁻¹
  have hd : (g.mapGL ℝ).val.det = 1 := by
    change ((g.mapGL ℝ).det : ℝ) = 1
    rw [Matrix.SpecialLinearGroup.det_mapGL]
    rfl
  have hm : HasDerivAt m c (z:ℂ) := by
    have h := (hasStrictDerivAt_smul (g := g.mapGL ℝ) (by rw [hd]; exact zero_lt_one) z).hasDerivAt
    rw [hd,Complex.ofReal_one,one_div] at h
    exact h
  have em : m z = ((g • z : ℍ) : ℂ) := by simp only [m,ofComplex_apply]
  have hinv : f ∘ m =ᶠ[𝓝 (z:ℂ)] f := by
    rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map]
    refine Eventually.of_forall fun w => ?_
    simp only [Function.comp_apply,m,ofComplex_apply,he,hi g hg]
  have dc (v : ℂ) : fderiv ℝ m z v = v*c := by
    rw [hm.differentiableAt.fderiv_restrictScalars ℝ, hm.hasFDerivAt.fderiv]
    rfl
  have df (v : ℂ) : fderiv ℝ f z v = fderiv ℝ f ((g • z : ℍ) : ℂ) (v*c) := by
    have h : DifferentiableAt ℝ f (m z) := em.symm ▸ smooth (g • z)
    rw [← hinv.fderiv_eq, fderiv_comp (z:ℂ) h (hm.differentiableAt.restrictScalars ℝ),
      ContinuousLinearMap.comp_apply,dc,em]
  rw [grad_formula he _ (smooth _),grad_formula he _ (smooth _),df,df,one_mul,
    mul_comm I c,pair_scale,ModularGroup.im_smul_eq_div_normSq]
  unfold c
  rw [Complex.normSq_inv,map_pow,div_pow,div_eq_mul_inv,mul_assoc]
  rfl

end Fill.Surface
