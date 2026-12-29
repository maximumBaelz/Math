import Step
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface
open ModularGroup CongruenceSubgroup Metric
namespace Witness

theorem ext_smooth (z : ℍ) : ContDiffAt ℝ ∞ ext (z:ℂ) :=
  regular.contDiffAt (Lift.openH.mem_nhds (show (z:ℂ) ∈ Lift.H from z.im_pos))

theorem line (z : ℍ) (v : ℂ) :
    HasDerivAt (fun t : ℝ => ext ((z:ℂ)+t • v)) (fderiv ℝ ext z v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => (z:ℂ)+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (z:ℂ)
  have h := ((ext_smooth z).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt ext (fderiv ℝ ext z) ((z:ℂ)+(0:ℝ) • v) := by simpa
  exact hd.comp_hasDerivAt 0 hl

theorem dx (z : ℍ) :
    HasDerivAt (u ∘ (coords z).x) (fderiv ℝ ext z (z.im:ℂ)) 0 := by
  apply (line z _).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  change u (horiz z t) = _
  rw [← extend_eq]
  congr 1
  apply Complex.ext <;> simp [horiz,point,mul_comm]

theorem dy (z : ℍ) :
    HasDerivAt (u ∘ (coords z).y) (fderiv ℝ ext z ((z.im:ℂ)*Complex.I)) 0 := by
  apply (line z _).congr_of_eventuallyEq
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < z.im+z.im*t :=
    (show Continuous (fun t : ℝ => z.im+z.im*t) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa using z.im_pos))
  filter_upwards [he] with t ht
  change u (vert z t) = _
  rw [← extend_eq]
  congr 1
  simp only [vert, ht, ↓reduceDIte]
  apply Complex.ext <;> simp [point,mul_comm]

theorem grad_cont : Continuous (grad coords u) := by
  unfold grad
  simp_rw [(dx _).deriv,(dy _).deriv]
  have h : Continuous (fun z : ℍ => fderiv ℝ ext (z:ℂ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((ext_smooth z).continuousAt_fderiv (by simp)).comp continuous_coe.continuousAt
  exact ((h.clm_apply (by fun_prop)).pow 2).add ((h.clm_apply (by fun_prop)).pow 2)

theorem act_cont (g : G) : Continuous (fun w : ℍ => (g • w : ℍ)) :=
  continuous_const_smul (g.mapGL ℝ)

theorem flat {g : G} {z : ℍ} (h : 3 < (g • z : ℍ).im) : grad coords u z = 0 := by
  have he : ext =ᶠ[𝓝 (z:ℂ)] fun _ => (1:ℝ) := by
    have h' : u =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
      filter_upwards [(continuous_im.comp (act_cont g)).continuousAt.eventually
        (lt_mem_nhds h)] with w hw
      change 3 < (g • w : ℍ).im at hw
      rw [← invariant g w,high _ (by linarith)]
      exact Real.smoothTransition.one_of_one_le (by linarith)
    have hi : ∀ᶠ w : ℍ in 𝓝 z, ext (w:ℂ) = 1 :=
      h'.mono fun w hw => (extend_eq w).trans hw
    exact UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z ▸
      (show ∀ᶠ x : ℂ in Filter.map UpperHalfPlane.coe (𝓝 z), ext x = 1 from hi)
  rw [grad,(dx _).deriv,(dy _).deriv,he.fderiv_eq]
  simp

theorem region_meas (N : ℕ) [NeZero N] : MeasurableSet (region N) :=
  MeasurableSet.iUnion fun q => (isClosed_fd.preimage (act_cont q.out)).measurableSet

theorem energy_finite (N : ℕ) [NeZero N] : Integrable (grad coords u) (area N) := by
  have hb (q : Sheets N) : ∃ B, ∀ z ∈ tile q, ‖grad coords u z‖ ≤ B := by
    obtain ⟨C,hC⟩ := (isCompact_truncatedFundamentalDomain 3).exists_bound_of_continuousOn
      (grad_cont.comp (act_cont q.out⁻¹)).continuousOn
    refine ⟨max C 0,fun z hz => ?_⟩
    by_cases h : 3 < (q.out • z : ℍ).im
    · rw [flat h,norm_zero]
      exact le_max_right _ _
    have hh := hC (q.out • z) ⟨hz,not_lt.mp h⟩
    rw [Function.comp_apply, inv_smul_smul] at hh
    exact hh.trans (le_max_left _ _)
  choose b hbound using hb
  obtain ⟨B,hB⟩ := Finite.exists_le b
  apply (integrable_const (μ:=area N) B).mono' grad_cont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (region_meas N)] with z hz
  obtain ⟨q,hq⟩ := mem_iUnion.mp hz
  exact (hbound q z hq).trans (hB q)

end Witness
end Surface
end Fill

