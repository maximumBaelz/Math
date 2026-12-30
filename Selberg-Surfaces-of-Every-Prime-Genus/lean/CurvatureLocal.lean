import Densities
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
open UpperHalfPlane
open scoped ContDiff RealInnerProductSpace
namespace Fill.Surface

namespace Liouville

/-- Straight lines in the source chart. We will use the perpendicular
directions `v` and `v * I` with equal length. -/
def line (z v : ℂ) (t : ℝ) := z + v * t

@[simp] lemma line_zero (z v : ℂ) : line z v 0 = z := by simp [line]

lemma line_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (line z v) v t := by
  have h := ((hasDerivAt_id' t).ofReal_comp.const_mul v).const_add z
  rw [Complex.ofReal_one, mul_one] at h
  exact h

lemma line_cont (z v : ℂ) : Continuous (line z v) :=
  continuous_iff_continuousAt.mpr fun t => (line_deriv z v t).continuousAt

lemma line_smooth (z v : ℂ) : ContDiff ℝ 2 (line z v) := by
  exact contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- Using `c = 0` gives twice the log norm, and `c = 1` gives the
denominator term in the Poincaré density on the disk. -/
def potential (c : ℝ) (f : ℂ → ℂ) (z : ℂ) := Real.log (c - ‖f z‖^2)

def second (g : ℂ → ℝ) (z v : ℂ) := deriv (deriv (g ∘ line z v)) 0

private def value (c : ℝ) (a b d : ℂ) : ℝ :=
  (-(2 * (⟪a, d⟫ + ‖b‖^2)) * (c - ‖a‖^2) - (2 * ⟪a, b⟫)^2) / (c - ‖a‖^2)^2

private lemma value_sum (c : ℝ) (a b d : ℂ) :
    value c a b d + value c a (b*Complex.I) (-d) = -4*c*‖b‖^2 / (c - ‖a‖^2)^2 := by
  have h : ⟪a, b⟫^2 + ⟪a, b * Complex.I⟫^2 = ‖a‖^2 * ‖b‖^2 := by
    simp only [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [value, value, norm_mul, Complex.norm_I, mul_one, inner_neg_right, ← add_div]
  congr 1
  linear_combination -4 * h

variable {f : ℂ → ℂ} {z : ℂ} {c : ℝ}

lemma smooth_potential (ha : AnalyticAt ℂ f z) (hn : c - ‖f z‖^2 ≠ 0) :
    ContDiffAt ℝ 2 (potential c f) z :=
  (contDiffAt_const.sub ((ha.contDiffAt.restrict_scalars ℝ).norm_sq ℝ)).log hn

private lemma second_potential (ha : AnalyticAt ℂ f z) (hn : c - ‖f z‖^2 ≠ 0) (v : ℂ) :
    second (potential c f) z v =
      value c (f z) (deriv f z * v) (deriv (deriv f) z * v * v) := by
  let g := f ∘ line z v
  let dg := fun t => deriv f (line z v t) * v
  have h0 : AnalyticAt ℂ f (line z v 0) := by rwa [line_zero]
  have hg : HasDerivAt g (dg 0) 0 :=
    h0.differentiableAt.hasDerivAt.comp 0 (line_deriv z v 0)
  have hd : HasDerivAt dg (deriv (deriv f) (line z v 0) * v * v) 0 :=
    (h0.deriv.differentiableAt.hasDerivAt.comp 0 (line_deriv z v 0)).mul_const v
  have hd0 : c - ‖g 0‖^2 ≠ 0 := by simpa [g] using hn
  have h := (((hg.inner ℝ hd).const_mul 2).neg).fun_div (hg.norm_sq.const_sub c) hd0
  have he : deriv (potential c f ∘ line z v) =ᶠ[𝓝 (0:ℝ)]
      fun t => -(2 * ⟪g t, dg t⟫) / (c - ‖g t‖^2) := by
    filter_upwards [(line_cont z v).continuousAt.eventually h0.eventually_analyticAt,
      (hg.norm_sq.const_sub c).continuousAt.eventually_ne hd0] with t ht hne
    have ht' : HasDerivAt g (dg t) t :=
      ht.differentiableAt.hasDerivAt.comp t (line_deriv z v t)
    exact ((ht'.norm_sq.const_sub c).log hne).deriv
  simp only [Pi.neg_apply] at h
  rw [second, he.deriv.eq_of_nhds, h.deriv]
  simp only [real_inner_self_eq_norm_sq, g, dg, Function.comp_apply, line_zero, value]
  ring

/-- The Euclidean Laplacian in two orthogonal axes of length `‖v‖`. -/
lemma lap_potential (ha : AnalyticAt ℂ f z) (hn : c - ‖f z‖^2 ≠ 0) (v : ℂ) :
    second (potential c f) z v + second (potential c f) z (v*Complex.I) =
      -4*c*‖deriv f z * v‖^2 / (c - ‖f z‖^2)^2 := by
  rw [second_potential ha hn, second_potential ha hn, ← mul_assoc (deriv f z),
    show deriv (deriv f) z * (v * Complex.I) * (v * Complex.I) =
      -(deriv (deriv f) z * v * v) by
        rw [mul_assoc, ← sq, mul_pow, Complex.I_sq]
        ring,
    value_sum]

end Liouville
end Fill.Surface
