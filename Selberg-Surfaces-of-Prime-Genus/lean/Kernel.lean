import CuspGeometry
import Mathlib.Analysis.Calculus.SmoothSeries
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

namespace Kernel

def q (a b t : ℝ) := 1+a*t+b*t^2
def u (s t : ℝ) := 1+s*t
def w (s a b t : ℝ) := s*q a b t - u s t*(a+2*b*t)
def f (s a b t : ℝ) := (u s t / q a b t)^2
def d1 (s a b t : ℝ) := 2*u s t*w s a b t / q a b t ^ 3
def d2 (s a b t : ℝ) :=
  (2*(s*w s a b t - 2*b*u s t^2)*q a b t -
    6*u s t*w s a b t*(a+2*b*t)) / q a b t^4

theorem du (s t : ℝ) : HasDerivAt (u s) s t := by
  have hh := ((hasDerivAt_id' t).const_mul s).const_add 1
  rw [mul_one] at hh
  exact hh

theorem dq (a b t : ℝ) : HasDerivAt (q a b) (a+2*b*t) t := by
  convert! (du a t).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul b) using 1
  ring

theorem dw (s a b t : ℝ) : HasDerivAt (w s a b) (-(2*b)*u s t) t := by
  convert! ((dq a b t).const_mul s).fun_sub
    ((du s t).fun_mul (((hasDerivAt_id' t).const_mul (2*b)).const_add a)) using 1
  ring

theorem df {a b t : ℝ} (s : ℝ) (hne : q a b t ≠ 0) :
    HasDerivAt (f s a b) (d1 s a b t) t := by
  convert! ((du s t).fun_div (dq a b t) hne).fun_pow 2 using 1
  norm_num [d1,w]
  field_simp

theorem ddf {a b t : ℝ} (s : ℝ) (hne : q a b t ≠ 0) :
    HasDerivAt (d1 s a b) (d2 s a b t) t := by
  convert! (((du s t).const_mul 2).fun_mul (dw s a b t)).fun_div
    ((dq a b t).fun_pow 3) (pow_ne_zero 3 hne) using 1
  unfold d2
  field_simp
  ring

def box := Icc (-2:ℝ) 2 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (-(1/4):ℝ) (1/4)

theorem q_ne {a b t : ℝ} (hx : (a,b,t) ∈ box) : q a b t ≠ 0 := by
  obtain ⟨⟨a1,a2⟩,⟨b1,_⟩,t1,t2⟩ := hx
  have h : |a*t| ≤ 2*(1/4:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨a1,a2⟩) (abs_le.mpr ⟨t1,t2⟩) (abs_nonneg _) (by norm_num)
  unfold q
  exact ne_of_gt (by linarith [(abs_le.mp h).1, mul_nonneg (show 0 ≤ b from b1) (sq_nonneg t)])

theorem bounds (s : ℝ) :
    ∃ C : ℝ, ∀ a b t : ℝ, (a,b,t) ∈ box → ‖d1 s a b t‖ ≤ C ∧ ‖d2 s a b t‖ ≤ C := by
  have hk : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have c1 : ContinuousOn (fun z : ℝ × ℝ × ℝ => d1 s z.1 z.2.1 z.2.2) box := by
    apply ContinuousOn.div
    · unfold w q u; fun_prop
    · unfold q; fun_prop
    · exact fun _ hx => pow_ne_zero _ (q_ne hx)
  have c2 : ContinuousOn (fun z : ℝ × ℝ × ℝ => d2 s z.1 z.2.1 z.2.2) box := by
    apply ContinuousOn.div
    · unfold w q u; fun_prop
    · unfold q; fun_prop
    · exact fun _ hx => pow_ne_zero _ (q_ne hx)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn c1
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn c2
  exact ⟨max C D, fun a b t hx => ⟨(hC (a,b,t) hx).trans (le_max_left ..),
    (hD (a,b,t) hx).trans (le_max_right ..)⟩⟩

end Kernel
end Fill

