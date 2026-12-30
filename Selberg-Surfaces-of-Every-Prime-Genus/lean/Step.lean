import Consequences
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

open ModularGroup CongruenceSubgroup Metric
namespace Witness

def step (x : ℝ) := Real.smoothTransition (x-2)
def u (z : ℍ) := step (rep (pr z)).im
def ext (w : ℂ) := if h : 0 < w.im then u ⟨w,h⟩ else 0

theorem extend_eq (z : ℍ) : ext z = u z := by simp [ext,z.im_pos]

theorem invariant (g : G) (z : ℍ) : u (g • z) = u z := by
  unfold u
  rw [pr_smul]

theorem cross (g : G) (z : ℍ) :
    (g • z : ℍ).im = z.im ∨ (g • z : ℍ).im * z.im ≤ 1 := by
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply]
  by_cases h : g 1 0 = 0
  · have hg := bottom_row_coprime g
    rw [h,Int.isCoprime_iff_gcd_eq_one] at hg
    have hd : (g 1 1).natAbs = 1 := by simpa [Int.gcd] using hg
    left
    rcases (show g 1 1 = 1 ∨ g 1 1 = -1 by omega) with e|e <;> simp [h,e]
  · right
    have hn : 1 ≤ (g 1 0:ℝ)^2 := by
      exact_mod_cast (show 1 ≤ (g 1 0)^2 by
        have : g 1 0 < 0 ∨ 0 < g 1 0 := by omega
        rcases this with hu|hu <;> nlinarith)
    have hb : z.im^2 ≤ Complex.normSq ((g 1 0:ℂ)*z+(g 1 1:ℂ)) := by
      simp only [Complex.normSq_apply,Complex.add_im,Complex.mul_im,
        Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero,← pow_two,UpperHalfPlane.coe_im]
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg z.im),
        sq_nonneg (((g 1 0:ℂ)*z+(g 1 1:ℂ)).re)]
    have hp := (sq_pos_of_pos z.im_pos).trans_le hb
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,one_mul,← pow_two]
    exact hb

theorem high (z : ℍ) (hz : 1/2 < z.im) : u z = step z.im := by
  let v := rep (pr z)
  have he : pr v = pr z := section_eq _
  obtain ⟨g,hg⟩ := (show MulAction.orbitRel G ℍ v z from Quotient.exact he)
  have hv : 1/2 < v.im := height (good _)
  change step v.im = _
  have hh := cross g z
  change (g • z : ℍ) = v at hg
  rw [hg] at hh
  rcases hh with h|h
  · rw [h]
  · have h1 : v.im ≤ 2 := by nlinarith
    have h2 : z.im ≤ 2 := by nlinarith
    rw [step,step,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h1),
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h2)]

def mob (g : G) (w : ℂ) := ((g 0 0:ℂ)*w+(g 0 1:ℂ))/((g 1 0:ℂ)*w+(g 1 1:ℂ))
theorem at_mob (g : G) (z : ℍ) : mob g z = ((g • z : ℍ):ℂ) := (Lift.action g z).symm

theorem regular : ContDiffOn ℝ ∞ ext Lift.H := by
  intro w hw
  let z : ℍ := ⟨w,hw⟩
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  have hne : (g 1 0:ℂ)*w+(g 1 1:ℂ) ≠ 0 := denom_ne_zero (g.mapGL ℝ) z
  have hs : ContDiffAt ℝ ∞ (mob g) w := by
    have hf : ContDiffAt ℂ ∞ (fun x : ℂ => (g 0 0:ℂ)*x+(g 0 1:ℂ)) w := by fun_prop
    have ht : ContDiffAt ℂ ∞ (fun x : ℂ => (g 1 0:ℂ)*x+(g 1 1:ℂ)) w := by fun_prop
    exact (hf.div ht hne).restrict_scalars ℝ
  have hi : ContDiffAt ℝ ∞ (fun x => (mob g x).im) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w hs
  have he : 1/2 < (mob g w).im := by
    change 1/2 < (mob g z).im
    rw [at_mob]
    exact height hg
  have hl : ContDiffAt ℝ ∞ (fun x => step (mob g x).im) w :=
    Real.smoothTransition.contDiffAt.comp w (hi.sub contDiffAt_const)
  apply ContDiffAt.contDiffWithinAt
  apply hl.congr_of_eventuallyEq
  filter_upwards [Lift.openH.mem_nhds hw,hi.continuousAt.eventually (lt_mem_nhds he)] with x hx h
  let a : ℍ := ⟨x,hx⟩
  change ext a = step (mob g a).im
  change 1/2 < (mob g a).im at h
  rw [at_mob] at h
  rw [extend_eq,← invariant g a,high _ h,at_mob]; rfl

end Witness
end Surface
end Fill

