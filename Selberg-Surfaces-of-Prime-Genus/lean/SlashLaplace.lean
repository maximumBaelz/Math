import Diamonds
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

open InnerProductSpace
open Complex (I)
variable {f u : Form} {z : ℂ}

theorem hess_comp (hf : ContDiffAt ℝ 2 f (u z)) (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (f ∘ u)) z v v =
      fderiv ℝ f (u z) (fderiv ℝ (fderiv ℝ u) z v v) +
      fderiv ℝ (fderiv ℝ f) (u z) (fderiv ℝ u z v) (fderiv ℝ u z v) := by
  have h₁ : DifferentiableAt ℝ (fderiv ℝ f) (u z) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h₂ : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have du := hu.differentiableAt (by norm_num)
  have hloc : fderiv ℝ (f ∘ u) =ᶠ[𝓝 z]
      fun x => ((fderiv ℝ f ∘ u) x).comp (fderiv ℝ u x) := by
    filter_upwards [hu.eventually (by simp), du.continuousAt.eventually (hf.eventually (by simp))]
      with x hx hfx
    exact fderiv_comp x (hfx.differentiableAt (by norm_num)) (hx.differentiableAt (by norm_num))
  rw [hloc.fderiv_eq,fderiv_clm_comp (h₁.comp z du) h₂, fderiv_comp z h₁ du]
  rfl

theorem hess_scale (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (w : ℂ) :
    B w w + B (I*w) (I*w) = (Complex.normSq w : ℂ) * (B 1 1 + B I I) := by
  have eq (x y : ℂ) : B x y =
      (x.re : ℂ)*((y.re:ℂ)*B 1 1 + (y.im:ℂ)*B 1 I) +
      (x.im:ℂ)*((y.re:ℂ)*B I 1 + (y.im:ℂ)*B I I) := by
    have exp (v : ℂ) : v.re • (1:ℂ) + v.im • I = v := by
      simp [Complex.real_smul]
    calc
      B x y = B (x.re • (1:ℂ) + x.im • I) (y.re • (1:ℂ) + y.im • I) := by rw [exp,exp]
      _ = _ := by
        simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply]
        simp only [Complex.real_smul]
        ring
  rw [eq w w, eq (I*w) (I*w), Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem hol_laplace (hf : ContDiffAt ℝ 2 f (u z)) (hu : AnalyticAt ℂ u z)
    {w : ℂ} (du : HasDerivAt u w z) :
    Δ (f ∘ u) z = (Complex.normSq w : ℂ) * Δ f (u z) := by
  have h : ContDiffAt ℝ 2 u z := hu.contDiffAt.restrict_scalars ℝ
  have hh : Δ u z = 0 := hu.harmonicAt.2.eq_of_nhds
  have hd (v : ℂ) : fderiv ℝ u z v = v*w := by
    rw [du.differentiableAt.fderiv_restrictScalars ℝ, du.hasFDerivAt.fderiv]
    rfl
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hh ⊢
  rw [hess_comp hf h,hess_comp hf h,add_add_add_comm, ← map_add, hh, map_zero,
    zero_add,hd,hd, one_mul]
  exact hess_scale _ _

end Fill.Lift.Slash
