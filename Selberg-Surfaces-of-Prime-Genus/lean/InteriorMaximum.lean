import InteriorLines

/-! A two-point maximum principle on the complex plane. At an interior
maximum off the diagonal, move the points in opposite directions along
their joining line, then in the same direction perpendicular to that line.
The two second derivative tests recover the difference of Laplacians. -/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Laplacian RealInnerProductSpace
namespace Fill.Lift.Slash.Interior

open Complex (I)

def penalty (D C : ℝ) (a b : ℂ) : ℝ :=
  D * (‖a-b‖ - ‖a-b‖^2) + C * (‖a-I‖^2 + ‖b-I‖^2)

def score (f : ℂ → ℝ) (D C : ℝ) (p : ℂ × ℂ) : ℝ :=
  f p.1 - f p.2 - penalty D C p.1 p.2

private lemma path_sq (a u : ℂ) (t : ℝ) :
    ‖path a u t - I‖^2 = ‖a-I‖^2 + 2*t*⟪a-I,u⟫ + t^2*‖u‖^2 := by
  have he : path a u t - I = (a-I) + t • u := by unfold path; abel
  rw [he, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private lemma penalty_along (D C k : ℝ) {a b u v : ℂ} (he : u-v = k • (a-b)) :
    ∃ L : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      penalty D C (path a u t) (path b v t) = penalty D C a b +
        ((C*(‖u‖^2 + ‖v‖^2) - D*k^2*‖a-b‖^2)*t^2 + L*t) := by
  refine ⟨D*(k*‖a-b‖ - 2*k*‖a-b‖^2) + 2*C*(⟪a-I,u⟫ + ⟪b-I,v⟫), ?_⟩
  have h : Continuous (fun t : ℝ => 1 + t*k) := by fun_prop
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds (by simp : 0 < 1 + 0*k))] with t ht
  have hs : path a u t - path b v t = (1 + t*k) • (a-b) := by
    calc
      _ = (a-b) + t • (u-v) := by rw [smul_sub]; unfold path; abel
      _ = _ := by rw [he, smul_smul, add_smul, one_smul]
  rw [penalty, path_sq, path_sq, hs, norm_smul, Real.norm_of_nonneg (le_of_lt ht), penalty]
  ring

variable {f : ℂ → ℝ} {a b : ℂ} {C D : ℝ}

lemma max_along (ha : ContDiffAt ℝ 2 f a) (hb : ContDiffAt ℝ 2 f b)
    (hm : IsLocalMax (score f D C) (a,b))
    (u v : ℂ) (k : ℝ) (he : u-v = k • (a-b)) :
    hess f a u - hess f b v ≤ 2 * (C*(‖u‖^2 + ‖v‖^2) - D*k^2*‖a-b‖^2) := by
  obtain ⟨L,hl⟩ := penalty_along D C k he
  apply ((path_jet ha u).sub (path_jet hb v)).compare (quadratic_jet _ L)
  have ht := (path_tendsto a u).prodMk_nhds (path_tendsto b v)
  filter_upwards [ht.eventually hm, hl] with t h₁ h₂
  change f (path a u t) - f (path b v t) - penalty D C (path a u t) (path b v t) ≤
    f a - f b - penalty D C a b at h₁
  rw [h₂] at h₁
  simp only [Function.comp_apply, path_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero, add_zero, sub_zero]
  linarith

theorem max_laplacian (ha : ContDiffAt ℝ 2 f a) (hb : ContDiffAt ℝ 2 f b)
    (hm : IsLocalMax (score f D C) (a,b)) (hne : a ≠ b) :
    (Δ f) a - (Δ f) b ≤ 8 * (C-D) := by
  let v := a-b
  have hv : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hm₁ := max_along ha hb hm v (-v) 2 (by rw [sub_neg_eq_add, two_smul])
  have hm₂ := max_along ha hb hm (I*v) (I*v) 0 (by simp)
  rw [hess_neg, norm_neg] at hm₁
  rw [norm_mul, Complex.norm_I, one_mul] at hm₂
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [mul_sub, ← hess_trace, ← hess_trace]
  unfold v at *
  linarith

end Fill.Lift.Slash.Interior
