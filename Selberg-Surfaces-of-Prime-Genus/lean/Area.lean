import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Tiles
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Infimum
import Diamonds
import TheoremB
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill


open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups
namespace Surface

open ModularGroup
open scoped ENNReal NNReal

theorem fd_finite : volume fd < ∞ := by
  let S := UpperHalfPlane.coe '' fd
  let T := Icc (-(1/2):ℝ) (1/2) ×ˢ Ioi (1/2:ℝ)
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-(1/2):ℝ) (1/2)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have h2 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1/2)
  have hp : IntegrableOn (fun w : ℝ × ℝ => 1 * w.2^(-2:ℝ)) T := by
    have hi := Integrable.mul_prod h1 h2
    rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hi
    exact hi
  have hs : S ⊆ Complex.measurableEquivRealProd ⁻¹' T := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨abs_le.mp hz.2,height hz⟩
  have hi := ((Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hp).mono_set hs
  rw [volume_eq_lintegral]
  refine lt_of_eq_of_lt ?_ hi.hasFiniteIntegral
  apply setLIntegral_congr_fun
  · rw [coe_fd]
    measurability
  · rintro _ ⟨z,hz,rfl⟩
    simp only [Function.comp_apply,Complex.measurableEquivRealProd_apply,one_mul,
      ← ofReal_norm, ENNReal.coe_nnreal_eq,NNReal.coe_pow,NNReal.coe_inv,
      coe_nnnorm,Real.norm_eq_abs, UpperHalfPlane.coe_im,
      Real.rpow_neg z.im_pos.le, Real.rpow_two, abs_of_pos z.im_pos,
      abs_of_nonneg (show 0 ≤ (z.im^2)⁻¹ by positivity),one_div,inv_pow]

theorem fd_positive : 0 < volume fd := by
  rw [volume_eq_lintegral]
  rw [lintegral_pos_iff_support (by fun_prop)]
  have he : (UpperHalfPlane.coe '' fdo).Nonempty := by
    rw [coe_fdo]
    exact ⟨2*Complex.I,by norm_num [norm_mul]⟩
  have ho : IsOpen (UpperHalfPlane.coe '' fdo) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap fdo ModularGroup.isOpen_fdo
  apply lt_of_lt_of_le (ho.measure_pos volume he)
  rw [Measure.restrict_apply (by measurability)]
  apply measure_mono
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨by simp [Function.mem_support,z.im_ne_zero],⟨z,fdo_subset_fd hz,rfl⟩⟩

instance area_finite (N : ℕ) [NeZero N] : IsFiniteMeasure (area N) := by
  let := Fintype.ofFinite (Sheets N)
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  exact (measure_iUnion_fintype_le volume (fun q : Sheets N => tile q)).trans_lt
    (ENNReal.sum_lt_top.mpr (fun q _ => (tile_vol q).trans_lt fd_finite))

instance area_nonzero (N : ℕ) : NeZero (area N) := by
  let q : Sheets N := QuotientGroup.mk 1
  constructor
  apply Measure.measure_univ_pos.mp
  rw [area,Measure.restrict_apply_univ]
  exact (fd_positive.trans_eq (tile_vol q).symm).trans_le
    (measure_mono (subset_iUnion (fun i : Sheets N => tile i) q))

end Surface
end Fill

