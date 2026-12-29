import Tiles
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! The sides of the closed modular region have zero hyperbolic area. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set UpperHalfPlane MeasureTheory ModularGroup
open scoped Pointwise

private theorem vertical_null (x : ℝ) : volume {z : ℂ | z.re = x} = 0 := by
  have he : {z : ℂ | z.re = x} = Complex.measurableEquivRealProd ⁻¹' ({x} ×ˢ univ) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

theorem fd_sdiff_fdo_null : volume (fd \ fdo) = 0 := by
  have hnull : volume (UpperHalfPlane.coe '' (fd \ fdo)) = 0 := by
    rw [image_sdiff UpperHalfPlane.coe_injective, coe_fd, coe_fdo]
    apply measure_mono_null _ (measure_union_null (Measure.addHaar_sphere volume (0 : ℂ) 1)
      (measure_union_null (vertical_null (1/2)) (vertical_null (-(1/2)))))
    rintro z ⟨⟨hy,hn,hx⟩,ho⟩
    rcases hn.eq_or_lt with he | hn
    · left
      rwa [Metric.mem_sphere, dist_zero_right, eq_comm]
    right
    have he : |z.re| = 1/2 := hx.eq_or_lt.resolve_right (fun h => ho ⟨hy,hn,h⟩)
    rcases le_total 0 z.re with h | h
    · left
      rwa [abs_of_nonneg h] at he
    · right
      rw [abs_of_nonpos h] at he
      exact neg_eq_iff_eq_neg.mp he
  rw [volume_eq_lintegral, Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]

instance modularInvariantVolume : SMulInvariantMeasure G ℍ volume :=
  ⟨fun g s _ => measure_preimage_smul volume (g.mapGL ℝ) s⟩

instance modularContinuousConstSMul : ContinuousConstSMul G ℍ :=
  ⟨fun g => continuous_const_smul (g.mapGL ℝ)⟩

theorem measurableSet_tile {N : ℕ} (q : Sheets N) : MeasurableSet (tile q) :=
  (isClosed_fd.preimage (continuous_const_smul q.out)).measurableSet

theorem measurableSet_region (N : ℕ) [NeZero N] : MeasurableSet (region N) :=
  MeasurableSet.iUnion measurableSet_tile

theorem smul_fd_sdiff_fdo_null (g : G) :
    volume ((fun z : ℍ => g • z) ⁻¹' (fd \ fdo)) = 0 :=
  (measure_preimage_smul volume (g.mapGL ℝ) _).trans fd_sdiff_fdo_null

end Fill.Surface
