import CuspEdgeHeight

/-! Exact integrability threshold for powers of the smooth modular height. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology UpperHalfPlane ModularGroup
open scoped NNReal ENNReal
namespace Fill.Surface.Edge

/-- Hyperbolic area contributes a factor `y⁻²` in Euclidean coordinates. -/
private theorem euclidean (s : ℝ) :
    IntegrableOn (fun z : ℍ => z.im ^ s) fd ↔
      IntegrableOn (fun z : ℂ => z.im ^ (s-2)) (UpperHalfPlane.coe '' fd) := by
  let d (z : ℍ) := (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2
  have hd : Measurable d := by
    have hc : Continuous d := by
      refine .pow (.div₀ continuous_const ?_ ?_) _
      · exact continuous_im.subtype_mk _
      · exact fun z => NNReal.ne_iff.mp z.im_ne_zero
    exact hc.measurable
  have he : (fun z : ℍ => (d z : ℝ) • (z.im ^ s)) =
      (fun z : ℂ => z.im ^ (s-2)) ∘ UpperHalfPlane.coe := by
    funext z
    simp only [d, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk,
      smul_eq_mul, Function.comp_apply, UpperHalfPlane.coe_im, Real.rpow_sub z.im_pos,
      Real.rpow_two]
    ring
  rw [measurableEmbedding_coe.integrableOn_iff_comap (image_subset_range _ _),
    preimage_image_eq fd UpperHalfPlane.coe_injective]
  unfold IntegrableOn
  rw [volume_def, restrict_withDensity isClosed_fd.measurableSet,
    integrable_withDensity_iff_integrable_coe_smul hd, he]

private def strip := Icc (-(1/2 : ℝ)) (1/2)

/-- The modular region contains the strip above height one, and is contained
in the strip above height one half. Both have horizontal width one. -/
private theorem height_moment (s : ℝ) :
    IntegrableOn (fun z : ℍ => z.im ^ s) fd ↔ s < 1 := by
  rw [euclidean]
  have h (t : ℝ) :
      IntegrableOn (fun z : ℂ => z.im ^ (s-2))
        (Complex.measurableEquivRealProd ⁻¹' (strip ×ˢ Ioi t)) ↔
      IntegrableOn (fun w : ℝ × ℝ => w.2 ^ (s-2)) (strip ×ˢ Ioi t) :=
    Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding
        (f := fun w : ℝ × ℝ => w.2 ^ (s-2)) (s := strip ×ˢ Ioi t)
  constructor
  · intro hi
    have hs : Complex.measurableEquivRealProd ⁻¹' (strip ×ˢ Ioi 1) ⊆
        UpperHalfPlane.coe '' fd := by
      intro z hz
      have hx : z.re ∈ strip := hz.1
      have hy : 1 < z.im := hz.2
      rw [coe_fd, mem_ofPred_eq, ← Complex.one_le_normSq_iff, Complex.normSq_apply]
      exact ⟨by linarith, by nlinarith [sq_nonneg z.re], abs_le.mpr hx⟩
    have hp := (h 1).mp (hi.mono_set hs)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
    have : NeZero (volume.restrict strip) := by
      constructor
      rw [← Measure.measure_univ_pos, Measure.restrict_apply_univ, strip, Real.volume_Icc]
      norm_num
    obtain ⟨x,hx⟩ := hp.prod_right_ae.exists
    have he : s-2 < -1 := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hx
    linarith
  · intro hs
    have h₁ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) strip :=
      integrableOn_const (by rw [strip, Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h₂ := integrableOn_Ioi_rpow_of_lt (show s-2 < -1 by linarith)
      (by norm_num : (0:ℝ) < 1/2)
    have hp : IntegrableOn (fun w : ℝ × ℝ => w.2 ^ (s-2)) (strip ×ˢ Ioi (1/2)) := by
      have hi := Integrable.mul_prod h₁ h₂
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hi
      simpa only [one_mul, IntegrableOn] using! hi
    apply ((h (1/2)).mpr hp).mono_set
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨abs_le.mp hz.2,height hz⟩

private theorem trial_fd {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (trial s) fd ↔ s < 1 := by
  rw [← height_moment]
  constructor
  · intro hi
    have hc : Continuous (fun z : ℍ => z.im ^ s) :=
      continuous_im.rpow_const fun _ => Or.inr hs
    apply Integrable.mono' hi hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem isClosed_fd.measurableSet] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg z.im_pos.le _), trial, H_high z (height hz)]
    exact Real.rpow_le_rpow z.im_pos.le (ramp_lower z.im_pos) hs
  · intro hi
    apply (Integrable.const_mul hi ((7 : ℝ) ^ s)).mono' (trial_cont s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem isClosed_fd.measurableSet] with z hz
    rw [Real.norm_of_nonneg (trial_pos s z).le, trial, H_high z (height hz),
      ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 7) z.im_pos.le]
    exact Real.rpow_le_rpow (z.im_pos.le.trans (ramp_lower z.im_pos))
      (ramp_upper (height hz)) hs

/-- The threshold on the modular quotient persists on every finite cover. -/
theorem integrable_iff (N : ℕ) [NeZero N] {s : ℝ} (hs : 0 ≤ s) :
    Integrable (trial s) (area N) ↔ s < 1 := by
  have ht (q : Sheets N) : IntegrableOn (trial s) (tile q) ↔ s < 1 := by
    have he : trial s ∘ (fun z : ℍ => q.out • z) = trial s := funext (trial_invariant s q.out)
    have hi := (measurePreserving_smul q.out (volume : Measure ℍ)).integrableOn_comp_preimage
      (measurableEmbedding_const_smul q.out) (f := trial s) (s := fd)
    rw [he] at hi
    exact hi.trans (trial_fd hs)
  change IntegrableOn (trial s) (⋃ q : Sheets N, tile q) ↔ _
  rw [integrableOn_finite_iUnion]
  exact ⟨fun hi => (ht (QuotientGroup.mk 1)).mp (hi _), fun h q => (ht q).mpr h⟩

end Fill.Surface.Edge
