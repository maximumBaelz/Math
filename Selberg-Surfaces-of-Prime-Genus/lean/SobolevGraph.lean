import SobolevGraphLinear
import Filling

/-! The cusp and filled H¹ variational gaps, with the two measures and test
classes from the modular surface. Both use strong graph convergence. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology UpperHalfPlane
open scoped ContDiff RealInnerProductSpace

namespace Fill.Surface
open Q Q.Sobolev

theorem tests_derivatives_continuous {N : ℕ} {u : ℍ → ℝ} (ht : u ∈ tests N) :
    Continuous u ∧ Continuous (dx coords u) ∧ Continuous (dy coords u) := by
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
  have hx (z : ℍ) : HasDerivAt (u ∘ (coords z).x) (fderiv ℝ f z (z.im : ℂ)) 0 := by
    apply (line z _).congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    change u (horiz z t) = _
    rw [← he]
    congr 1
    apply Complex.ext <;> simp [horiz,point,mul_comm]
  have hy (z : ℍ) :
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
  have hc : Continuous (fun z : ℍ => fderiv ℝ f (z:ℂ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((hs z).continuousAt_fderiv (by simp)).comp continuous_coe.continuousAt
  refine ⟨(hf.continuousOn.comp_continuous continuous_coe (fun z => z.im_pos)).congr he, ?_⟩
  unfold dx dy
  simp_rw [(hx _).deriv, (hy _).deriv]
  exact ⟨hc.clm_apply (by fun_prop),hc.clm_apply (by fun_prop)⟩

def testSubmodule (N : ℕ) : Submodule ℝ (ℍ → ℝ) where
  carrier := tests N
  zero_mem' := ⟨⟨fun _ => 0,contDiffOn_const,fun _ => rfl⟩,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨⟨f,hf,he⟩,hi⟩ ⟨⟨g,hg,hg'⟩,hj⟩
    exact ⟨⟨fun z => f z + g z,hf.add hg,fun z => congrArg₂ (· + ·) (he z) (hg' z)⟩,
      fun a ha z => congrArg₂ (· + ·) (hi a ha z) (hj a ha z)⟩
  smul_mem' := by
    rintro c u ⟨⟨f,hf,he⟩,hi⟩
    exact ⟨⟨fun z => c • f z,hf.const_smul c,fun z => congrArg (c • ·) (he z)⟩,
      fun a ha z => congrArg (c • ·) (hi a ha z)⟩

def filledTestSubmodule (N : ℕ) : Submodule ℝ (ℍ → ℝ) where
  carrier := filledTests N
  zero_mem' := ⟨(testSubmodule N).zero_mem,fun _ => ⟨fun _ => 0,contDiffOn_const,fun _ => rfl⟩⟩
  add_mem' := by
    rintro u v ⟨hu,hf⟩ ⟨hv,hg⟩
    refine ⟨(testSubmodule N).add_mem hu hv,fun a => ?_⟩
    obtain ⟨f,hf,he⟩ := hf a
    obtain ⟨g,hg,hg'⟩ := hg a
    exact ⟨fun z => f z + g z,hf.add hg,fun z => congrArg₂ (· + ·) (he z) (hg' z)⟩
  smul_mem' := by
    rintro c u ⟨hu,hf⟩
    refine ⟨(testSubmodule N).smul_mem c hu,fun a => ?_⟩
    obtain ⟨f,hf,he⟩ := hf a
    exact ⟨fun z => c • f z,hf.const_smul c,fun z => congrArg (c • ·) (he z)⟩

variable (μ : Measure ℍ)

theorem tests_measurable (N : ℕ) : MeasurableClass μ coords (tests N) := by
  intro _ hu
  obtain ⟨hc,hx,hy⟩ := tests_derivatives_continuous hu
  exact ⟨hc.aestronglyMeasurable,hx.aestronglyMeasurable,hy.aestronglyMeasurable⟩

theorem filledTests_measurable (N : ℕ) : MeasurableClass μ coords (filledTests N) :=
  fun u hu => tests_measurable μ N u hu.1

variable [IsFiniteMeasure μ] [NeZero μ] {N : ℕ} {F : X → ℝ}

def cuspH1 (N : ℕ) : Submodule ℝ (Triple μ) :=
  completedSubmodule (cuspArea μ) coords (testSubmodule N)

def filledH1 (hn : 7 ≤ N) (h : Uniformized N F) : Submodule ℝ (Triple μ) :=
  completedSubmodule (filledArea μ hn h) coords (filledTestSubmodule N)

theorem cuspH1_coe (N : ℕ) :
    (cuspH1 μ N : Set (Triple μ)) = H1 (cuspArea μ) coords (tests N) :=
  completedSubmodule_coe _ _ (testSubmodule N)

theorem filledH1_coe (hn : 7 ≤ N) (h : Uniformized N F) :
    (filledH1 μ hn h : Set (Triple μ)) = H1 (filledArea μ hn h) coords (filledTests N) :=
  completedSubmodule_coe _ _ (filledTestSubmodule N)

instance cuspH1_complete (N : ℕ) : CompleteSpace ↥(cuspH1 μ N) := by
  change CompleteSpace ↥(H1 (cuspArea μ) coords (tests N))
  infer_instance

instance filledH1_complete (hn : 7 ≤ N) (h : Uniformized N F) :
    CompleteSpace ↥(filledH1 μ hn h) := by
  change CompleteSpace ↥(H1 (filledArea μ hn h) coords (filledTests N))
  infer_instance

def cuspH1Gap (N : ℕ) := graphGap (cuspArea μ) coords (tests N)
def filledH1Gap (hn : 7 ≤ N) (h : Uniformized N F) :=
  graphGap (filledArea μ hn h) coords (filledTests N)

theorem cuspH1Gap_eq (N : ℕ) : cuspH1Gap μ N = cuspGap μ N :=
  graphGap_eq (tests_measurable μ N)

theorem filledH1Gap_eq (hn : 7 ≤ N) (h : Uniformized N F) :
    filledH1Gap μ hn h = filledGap μ hn h :=
  graphGap_eq (filledTests_measurable μ N)

theorem H1_comparison [NeZero N] (hn : 7 ≤ N) (h : Uniformized N F) :
    metric F * cuspH1Gap (area N) N ≤ filledH1Gap (area N) hn h := by
  rw [cuspH1Gap_eq, filledH1Gap_eq]
  exact (comparison_at_level hn h).1

end Fill.Surface
