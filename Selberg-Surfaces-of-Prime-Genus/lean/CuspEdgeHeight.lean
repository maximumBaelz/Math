import DomainEnergy
import NonemptyTest
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A smooth modular height whose logarithm has hyperbolic gradient at most one. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology UpperHalfPlane ModularGroup
open scoped ContDiff
namespace Fill.Surface.Edge

/-- A smooth function constant below height two, with slope one above three.
The initial value ensures that `ramp y ≥ y` even in the transition interval. -/
def ramp (y : ℝ) := 3 + ∫ t in (0 : ℝ)..y, Witness.step t

theorem step_smooth : ContDiff ℝ ∞ Witness.step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem slope (y : ℝ) : HasDerivAt ramp (Witness.step y) y := by
  have hc := step_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add 3

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (slope y).differentiableAt, ?_⟩
  rw [show deriv ramp = Witness.step from funext fun y => (slope y).deriv]
  exact step_smooth

theorem ramp_low {y : ℝ} (hy : 0 < y) (h : y ≤ 2) : ramp y = 3 := by
  have e : EqOn Witness.step (fun _ => (0 : ℝ)) (uIcc 0 y) := by
    rw [uIcc_of_le hy.le]
    intro t ht
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (ht.2.trans h))
  rw [ramp, intervalIntegral.integral_congr e]
  simp

theorem ramp_base {y : ℝ} (hy : 0 < y) : 3 ≤ ramp y :=
  le_add_of_nonneg_right (intervalIntegral.integral_nonneg hy.le
    (fun _ _ => Real.smoothTransition.nonneg _))

theorem ramp_lower {y : ℝ} (hy : 0 < y) : y ≤ ramp y := by
  rcases le_total y 3 with h | h
  · exact h.trans (ramp_base hy)
  have e : EqOn Witness.step (fun _ => (1 : ℝ)) (uIcc 3 y) := by
    rw [uIcc_of_le h]
    intro t ht
    exact Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ t-2)
  have hc := step_smooth.continuous
  have hb := ramp_base (by norm_num : (0:ℝ) < 3)
  unfold ramp at hb ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 3)
    (hc.intervalIntegrable 3 y), intervalIntegral.integral_congr e,
    intervalIntegral.integral_const, smul_eq_mul]
  linarith

theorem ramp_upper {y : ℝ} (hy : 1/2 < y) : ramp y ≤ 7*y := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show (0 : ℝ) ≤ y by linarith)
    (step_smooth.continuous.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (1 : ℝ)))
    (fun _ _ => Real.smoothTransition.le_one _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold ramp
  linarith

def H (z : ℍ) := ramp (rep (pr z)).im

theorem H_invariant (g : G) (z : ℍ) : H (g • z) = H z := by rw [H, pr_smul]; rfl

theorem H_base (z : ℍ) : 3 ≤ H z := ramp_base (rep (pr z)).im_pos

theorem H_pos (z : ℍ) : 0 < H z := lt_of_lt_of_le (by norm_num) (H_base z)

/-- Whenever the height exceeds one half, reduction does not affect the
smooth height. Both competing representatives lie in the constant zone
unless their heights agree. -/
theorem H_high (z : ℍ) (hz : 1/2 < z.im) : H z = ramp z.im := by
  let v := rep (pr z)
  have he : pr v = pr z := section_eq _
  obtain ⟨g,hg⟩ := (show MulAction.orbitRel G ℍ v z from Quotient.exact he)
  have hv : 1/2 < v.im := height (good _)
  change ramp v.im = _
  have hh := Witness.cross g z
  change (g • z : ℍ) = v at hg
  rw [hg] at hh
  rcases hh with h | h
  · rw [h]
  · rw [ramp_low v.im_pos (by nlinarith), ramp_low z.im_pos (by nlinarith)]

def ambient (w : ℂ) := if h : 0 < w.im then H ⟨w,h⟩ else 0

theorem ambient_eq (z : ℍ) : ambient z = H z := by simp [ambient,z.im_pos]

theorem ambient_smooth : ContDiffOn ℝ ∞ ambient Lift.H := by
  intro w hw
  let z : ℍ := ⟨w,hw⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  have hne : (g 1 0:ℂ)*w+(g 1 1:ℂ) ≠ 0 := denom_ne_zero (g.mapGL ℝ) z
  have hs : ContDiffAt ℝ ∞ (Witness.mob g) w := by
    have hf : ContDiffAt ℂ ∞ (fun x : ℂ => (g 0 0:ℂ)*x+(g 0 1:ℂ)) w := by fun_prop
    have ht : ContDiffAt ℂ ∞ (fun x : ℂ => (g 1 0:ℂ)*x+(g 1 1:ℂ)) w := by fun_prop
    exact (hf.div ht hne).restrict_scalars ℝ
  have hi : ContDiffAt ℝ ∞ (fun x => (Witness.mob g x).im) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w hs
  have he : 1/2 < (Witness.mob g w).im := by
    change 1/2 < (Witness.mob g z).im
    rw [Witness.at_mob]
    exact height hg
  apply ContDiffAt.contDiffWithinAt
  apply (ramp_smooth.contDiffAt.comp w hi).congr_of_eventuallyEq
  filter_upwards [Lift.openH.mem_nhds hw,hi.continuousAt.eventually (lt_mem_nhds he)] with x hx h
  let a : ℍ := ⟨x,hx⟩
  change ambient a = ramp (Witness.mob g a).im
  change 1/2 < (Witness.mob g a).im at h
  rw [Witness.at_mob] at h
  rw [ambient_eq,← H_invariant g a,H_high _ h,Witness.at_mob]; rfl

theorem H_cont : Continuous H :=
  (ambient_smooth.continuousOn.comp_continuous continuous_coe
    (fun z => z.im_pos)).congr ambient_eq

def trial (s : ℝ) (z : ℍ) := H z ^ s

theorem trial_pos (s : ℝ) (z : ℍ) : 0 < trial s z := Real.rpow_pos_of_pos (H_pos z) s

theorem trial_cont (s : ℝ) : Continuous (trial s) :=
  H_cont.rpow_const (fun z => Or.inl (H_pos z).ne')

theorem trial_invariant (s : ℝ) (g : G) (z : ℍ) : trial s (g • z) = trial s z := by
  rw [trial, H_invariant]; rfl

theorem trial_test (s : ℝ) (N : ℕ) : trial s ∈ tests N := by
  refine ⟨⟨fun w => ambient w ^ s, ambient_smooth.rpow_const_of_ne ?_, ?_⟩,
    fun g _ z => trial_invariant s g z⟩
  · intro w hw
    let z : ℍ := ⟨w, hw⟩
    change ambient z ≠ 0
    rw [ambient_eq]
    exact (H_pos z).ne'
  · intro z
    simp only [ambient_eq, trial]

theorem square (s : ℝ) (z : ℍ) : trial s z ^ 2 = trial (s*2) z := by
  simpa [trial] using (Real.rpow_mul_natCast (H_pos z).le s 2).symm

end Fill.Surface.Edge
