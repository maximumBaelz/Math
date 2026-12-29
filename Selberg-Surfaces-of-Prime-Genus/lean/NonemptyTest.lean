import Gradient
import AtCusps
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface
open ModularGroup CongruenceSubgroup Metric
namespace Witness

theorem open_mass {s : Set ℍ} (op : IsOpen s) (hne : s.Nonempty) : 0 < volume s := by
  rw [volume_eq_lintegral,lintegral_pos_iff_support (by fun_prop)]
  have ho : IsOpen (UpperHalfPlane.coe '' s) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap s op
  apply lt_of_lt_of_le (ho.measure_pos volume (hne.image _))
  rw [Measure.restrict_apply (by measurability)]
  apply measure_mono
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨by simp [Function.mem_support,z.im_ne_zero],⟨z,hz,rfl⟩⟩

theorem distinct (c : ℝ) : ∃ z ∈ fdo, u z ≠ c := by
  let a := point 0 2 (by norm_num)
  let b := point 0 4 (by norm_num)
  have ha : a ∈ fdo := by
    change 1 < Complex.normSq a ∧ |a.re| < 1/2
    norm_num [a,point,Complex.normSq_apply,UpperHalfPlane.re]
  have hb : b ∈ fdo := by
    change 1 < Complex.normSq b ∧ |b.re| < 1/2
    norm_num [b,point,Complex.normSq_apply,UpperHalfPlane.re]
  have ha' : u a = 0 := (high a (by change (1:ℝ)/2 < 2; norm_num)).trans
    (Real.smoothTransition.zero_of_nonpos (by change (2:ℝ)-2 ≤ 0; norm_num))
  have hb' : u b = 1 := (high b (by change (1:ℝ)/2 < 4; norm_num)).trans
    (Real.smoothTransition.one_of_one_le (by change (1:ℝ) ≤ 4-2; norm_num))
  by_cases h : c = 0
  · exact ⟨b,hb,by rw [hb',h]; norm_num⟩
  exact ⟨a,ha,by rw [ha']; exact Ne.symm h⟩

theorem continuous_u : Continuous u :=
  (regular.continuousOn.comp_continuous continuous_coe (fun z => z.im_pos)).congr extend_eq

variable {N : ℕ} [NeZero N]
theorem nonzero_square (d : Area (area N)) (c : ℝ)
    (hi : Integrable (fun z => d.w z * translate u c z ^ 2) (area N)) :
    0 < mass2 d (translate u c) := by
  have area_eq (s : Set ℍ) : area N s = volume (s ∩ region N) :=
    Measure.restrict_apply' (region_meas N)
  unfold mass2
  rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (d.pos x).le (sq_nonneg _)) hi,
    area_eq]
  let q : Sheets N := QuotientGroup.mk 1
  let S := {z : ℍ | u z ≠ c} ∩ ((fun z : ℍ => q.out • z) ⁻¹' fdo)
  have op : IsOpen S := (isOpen_ne_fun continuous_u continuous_const).inter
    (isOpen_fdo.preimage (act_cont q.out))
  obtain ⟨z,hz,he⟩ := distinct c
  have hne : S.Nonempty := by
    refine ⟨q.out⁻¹ • z, ?_, ?_⟩
    · change u (q.out⁻¹ • z) ≠ c
      rw [invariant]
      exact he
    · change q.out • (q.out⁻¹ • z) ∈ fdo
      rw [smul_inv_smul]
      exact hz
  apply (open_mass op hne).trans_le
  apply measure_mono
  intro w hw
  exact ⟨mul_ne_zero (d.pos w).ne' (pow_ne_zero _ (sub_ne_zero.mpr hw.1)),
    mem_iUnion.mpr ⟨q, fdo_subset_fd hw.2⟩⟩

omit [NeZero N] in
theorem centered_mem (hn : 0 < N) (c : ℝ) : translate u c ∈ filledTests N := by
  have h := good_test hn
  refine ⟨shifted h.1 c,fun g => ?_⟩
  obtain ⟨f,hf,he⟩ := h.2 g
  exact ⟨fun z => f z-c,hf.sub contDiffOn_const,fun z => congrArg (fun x => x-c) (he z)⟩

theorem exists_test (d : Area (area N)) :
    Test d coords (filledTests N) (translate u (mean d u)) := by
  let c := mean d u
  let v := translate u c
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨hu,B,hB⟩ := regularity hn (good_test hn)
  obtain ⟨hv,C,hC⟩ := regularity hn (centered_mem hn c)
  have hi := d.finite.mul_bdd hu.aestronglyMeasurable (Eventually.of_forall hB)
  have hi' := d.finite.mul_bdd hv.aestronglyMeasurable (Eventually.of_forall hC)
  have h2 : Integrable (fun z => d.w z * v z^2) (area N) := by
    apply d.finite.mul_bdd (c := C^2) (g := fun z => v z^2)
      (hv.aestronglyMeasurable.pow 2)
    exact Eventually.of_forall fun z => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC z) 2
  refine ⟨centered_mem hn c,fun z => (dx z).differentiableAt.sub_const c,
    fun z => (dy z).differentiableAt.sub_const c,?_,hi',h2,recentre d u hi,
    nonzero_square d c h2⟩
  rw [unchanged]
  exact energy_finite N

theorem available {F : X → ℝ} (hn : 7 ≤ N) (h : Uniformized N F) :
    hasTest (area N) hn h := ⟨_,_,exists_test _,rfl⟩

end Witness
end Surface
end Fill

