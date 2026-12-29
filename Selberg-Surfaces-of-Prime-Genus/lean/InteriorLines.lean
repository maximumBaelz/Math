import Jets
import FiniteCuspBase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Laplacian RealInnerProductSpace
namespace Fill.Lift.Slash.Interior

open Complex (I)

def path (a v : ℂ) (t : ℝ) : ℂ := a + t • v

@[simp] lemma path_zero (a v : ℂ) : path a v 0 = a := by simp [path]

lemma path_deriv (a v : ℂ) (t : ℝ) : HasDerivAt (path a v) v t := by
  have h := ((hasDerivAt_id' t).smul_const v).const_add a
  rw [one_smul] at h
  exact h

lemma path_tendsto (a v : ℂ) : Tendsto (path a v) (𝓝 0) (𝓝 a) := by
  simpa only [path_zero] using (path_deriv a v 0).continuousAt.tendsto

def hess (f : ℂ → ℝ) (a v : ℂ) : ℝ := fderiv ℝ (fderiv ℝ f) a v v

/-- The second derivative of the restriction to a straight line. -/
lemma path_jet {f : ℂ → ℝ} {a : ℂ} (hf : ContDiffAt ℝ 2 f a) (v : ℂ) :
    Jet (f ∘ path a v) (fderiv ℝ f a v) (hess f a v) := by
  have hd : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (f ∘ path a v) (fderiv ℝ f (path a v t) v) t := by
    filter_upwards [(path_tendsto a v).eventually (hf.eventually (by decide))] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (path_deriv a v t)
  have h₂ : DifferentiableAt ℝ (fderiv ℝ f) (path a v 0) := by
    rw [path_zero]
    exact (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h := (h₂.hasFDerivAt.comp_hasDerivAt 0 (path_deriv a v 0)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  simp only [Function.comp_apply, path_zero, map_zero, add_zero] at h
  refine ⟨hd.mono (fun _ ht => ht.differentiableAt), ?_, ?_⟩
  · simpa only [path_zero] using hd.self_of_nhds
  · exact h.congr_of_eventuallyEq (hd.mono fun _ ht => ht.deriv)

lemma quadratic_jet (A B : ℝ) : Jet (fun t : ℝ => A*t^2 + B*t) B (2*A) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => A*s^2 + B*s) (2*A*t+B) t := by
    convert (((hasDerivAt_id' t).fun_pow 2).const_mul A).fun_add
      ((hasDerivAt_id' t).const_mul B) using 1
    push_cast
    ring
  refine ⟨Eventually.of_forall fun t => (hd t).differentiableAt, by simpa using hd 0, ?_⟩
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul (2*A)).add_const B
  rw [mul_one] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => (hd t).deriv)

lemma hess_neg (f : ℂ → ℝ) (a v : ℂ) : hess f a (-v) = hess f a v := by
  simp [hess]

private lemma rotate_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (w : ℂ) :
    B w w + B (I*w) (I*w) = ‖w‖^2 * (B 1 1 + B I I) := by
  have he (v : ℂ) : v.re • (1:ℂ) + v.im • I = v := by simp [Complex.real_smul]
  have exp (x y : ℂ) : B x y =
      x.re * (y.re * B 1 1 + y.im * B 1 I) + x.im * (y.re * B I 1 + y.im * B I I) := by
    calc
      _ = B (x.re • (1:ℂ) + x.im • I) (y.re • (1:ℂ) + y.im • I) := by rw [he, he]
      _ = _ := by
        simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
  rw [exp w w, exp (I*w) (I*w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma hess_trace (f : ℂ → ℝ) (a v : ℂ) :
    hess f a v + hess f a (I*v) = ‖v‖^2 * (Δ f) a := by
  simp only [hess, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact rotate_trace _ _

end Fill.Lift.Slash.Interior
