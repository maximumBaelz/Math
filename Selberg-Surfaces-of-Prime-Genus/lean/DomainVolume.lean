import Domain
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Hyperbolic area of the level-one region and of each principal level. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set Filter MeasureTheory UpperHalfPlane ModularGroup CongruenceSubgroup Real
open scoped ENNReal NNReal

private def planarDensity (z : ℂ) : ℝ≥0∞ :=
  (UpperHalfPlane.coe '' fd).indicator (fun w => ↑((1 / ‖w.im‖₊) ^ 2 : ℝ≥0)) z

private def strip : Set ℝ := Icc (-(1/2)) (1/2)

private theorem base_pos {x : ℝ} (hx : x ∈ strip) : 0 < √(1 - x^2) := by
  apply Real.sqrt_pos.mpr
  nlinarith [hx.1,hx.2]

private theorem slice_mem {x : ℝ} (hx : x ∈ strip) (y : ℝ) :
    Complex.measurableEquivRealProd.symm (x,y) ∈ UpperHalfPlane.coe '' fd ↔
    y ∈ Ici (√(1-x^2)) := by
  rw [coe_fd,mem_ofPred_eq,← Complex.one_le_normSq_iff,Complex.normSq_apply]
  change 0 < y ∧ 1 ≤ x*x + y*y ∧ |x| ≤ 1/2 ↔ √(1-x^2) ≤ y
  constructor
  · rintro ⟨hy,h,_⟩
    exact (Real.sqrt_le_left hy.le).mpr (by nlinarith)
  · intro hy
    refine ⟨(base_pos hx).trans_le hy,?_,abs_le.mpr hx⟩
    nlinarith [(Real.sqrt_le_iff.mp hy).2]

private theorem vertical_integral {a : ℝ} (ha : 0 < a) :
    (∫⁻ y in Ici a, ENNReal.ofReal (y ^ (-2 : ℝ))) = ENNReal.ofReal (1/a) := by
  have hl : (-2 : ℝ) < -1 := by norm_num
  have hp : 0 ≤ᵐ[volume.restrict (Ioi a)] (fun y => y ^ (-2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact Real.rpow_nonneg (ha.trans hy).le _
  rw [← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hl ha) hp,
    integral_Ioi_rpow_of_lt hl ha,show (-2 : ℝ) + 1 = -1 by norm_num,
    Real.rpow_neg_one]
  congr 1
  ring

private theorem slice_integral (x : ℝ) :
    (∫⁻ y, planarDensity (Complex.measurableEquivRealProd.symm (x,y))) =
    strip.indicator (fun t => ENNReal.ofReal (1/√(1-t^2))) x := by
  by_cases hx : x ∈ strip
  · rw [indicator_of_mem hx,← vertical_integral (base_pos hx),
      ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro y
    unfold planarDensity
    by_cases hy : y ∈ Ici (√(1-x^2))
    · rw [indicator_of_mem hy,indicator_of_mem ((slice_mem hx y).mpr hy)]
      have hp : 0 < y := (base_pos hx).trans_le hy
      change ↑((1 / ‖y‖₊) ^ 2 : ℝ≥0) = ENNReal.ofReal (y ^ (-2:ℝ))
      simp only [ENNReal.coe_nnreal_eq,NNReal.coe_pow,NNReal.coe_inv,
        coe_nnnorm,Real.norm_eq_abs, Real.rpow_neg hp.le, Real.rpow_two,abs_of_pos hp,
        one_div,inv_pow]
    · rw [indicator_of_notMem hy,indicator_of_notMem (mt (slice_mem hx y).mp hy)]
  · rw [indicator_of_notMem hx]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
    unfold planarDensity
    apply indicator_of_notMem
    rw [coe_fd]
    exact fun h => hx (abs_le.mp h.2.2)

private theorem horizontal_integral :
    (∫⁻ x in strip, ENNReal.ofReal (1/√(1-x^2))) = ENNReal.ofReal (π / 3) := by
  have hle : -(1/2 : ℝ) ≤ 1/2 := by norm_num
  have hc : ContinuousOn (fun x : ℝ => 1/√(1-x^2)) strip :=
    continuousOn_const.div (by fun_prop) (fun _ hx => (base_pos hx).ne')
  have hp : 0 ≤ᵐ[volume.restrict strip] (fun x : ℝ => 1/√(1-x^2)) :=
    Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity
  have hd : ∀ x ∈ uIcc (-(1/2:ℝ)) (1/2), HasDerivAt arcsin (1/√(1-x^2)) x := by
    rw [uIcc_of_le hle]
    intro x hx
    exact Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  have ha : arcsin (1/2) = π / 6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six (by constructor <;> linarith [Real.pi_pos])
  rw [strip,← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hp,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hle),
    Real.arcsin_neg,ha]
  congr 1
  ring

/-- Integration of dx dy / y² first in y and then over −1/2 ≤ x ≤ 1/2. -/
theorem volume_fd : volume fd = ENNReal.ofReal (π / 3) := by
  have h : Measurable planarDensity :=
    (show Measurable (fun w : ℂ => (↑((1 / ‖w.im‖₊)^2 : ℝ≥0) : ℝ≥0∞)) by fun_prop).indicator
      isClosed_coe_fd.measurableSet
  rw [volume_eq_lintegral,← lintegral_indicator isClosed_coe_fd.measurableSet]
  change (∫⁻ z, planarDensity z) = _
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp h,
    Measure.volume_eq_prod,lintegral_prod (fun p : ℝ × ℝ =>
      planarDensity (Complex.measurableEquivRealProd.symm p))
      (h.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  simp_rw [slice_integral]
  rw [lintegral_indicator (show MeasurableSet strip from measurableSet_Icc)]
  exact horizontal_integral

theorem area_formula {N : ℕ} (hn : 2 < N) :
    (area N).real univ = Nat.card (Sheets N) * (π / 3) := by
  rw [measureReal_def,area_univ hn,volume_fd,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)]

theorem covolume_formula {N : ℕ} (hn : 2 < N) :
    (covolume (Gamma N) ℍ volume).toReal = Nat.card (Sheets N) * (π / 3) := by
  rw [← area_eq_covolume hn]
  exact area_formula hn

end Fill.Surface
