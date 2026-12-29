import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

def b (v : ℝ) := 1 - Real.exp (-2*v)
def h (t : ℝ) := Real.log (Real.sinh t/t)
def d (t : ℝ) := Real.cosh t / Real.sinh t - 1/t
def dd (t : ℝ) := 1/t^2 - 1/(Real.sinh t)^2
def err (t : ℝ) := t*d t - b (h t)

theorem b_mono : StrictMono b := by
  intro x y hxy
  unfold b
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) _

theorem h_pos {t : ℝ} (ht : 0 < t) : 0 < h t :=
  log_pos ((one_lt_div ht).mpr (self_lt_sinh_iff.mpr ht))

theorem h_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt h (d t) t := by
  have hp := sinh_pos_iff.mpr ht
  unfold h d
  convert ((Real.hasDerivAt_sinh t).fun_div (hasDerivAt_id' t) ht.ne').log
    (div_pos hp ht).ne' using 1
  field_simp

theorem d_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt d (dd t) t := by
  have hp := sinh_pos_iff.mpr ht
  unfold d dd
  convert ((Real.hasDerivAt_cosh t).fun_div (Real.hasDerivAt_sinh t) hp.ne').fun_sub
    ((hasDerivAt_const t (1:ℝ)).fun_div (hasDerivAt_id' t) ht.ne') using 1
  rw [← sq, ← sq, Real.cosh_sq]
  field_simp
  ring

theorem exp_h {t : ℝ} (ht : 0 < t) : Real.exp (2*h t) = (Real.sinh t / t)^2 := by
  rw [two_mul, Real.exp_add, h, Real.exp_log (div_pos (sinh_pos_iff.mpr ht) ht), sq]

theorem b_h {t : ℝ} (ht : 0 < t) : b (h t) = 1 - t^2/(Real.sinh t)^2 := by
  rw [b, neg_mul, Real.exp_neg, exp_h ht, div_pow, inv_div]

theorem ode {t : ℝ} (ht : 0 < t) : t^2*dd t = b (h t) := by
  rw [b_h ht, dd, mul_sub, mul_one_div, mul_one_div, div_self (pow_ne_zero _ ht.ne')]

theorem from_zero {f : ℝ → ℝ} (c : ContinuousOn f (Ici 0)) (z : f 0 = 0)
    (p : ∀ x : ℝ, 0 < x → ∃ y, HasDerivAt f y x ∧ 0 ≤ y)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) c
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨y,hy,_⟩ := p x hx
      exact hy.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      obtain ⟨y,hy,h0⟩ := p x hx
      rwa [hy.deriv]
  simpa only [z] using mono (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)) (show t ∈ Ici 0 from ht) ht

theorem lin_aux {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t*cosh t - sinh t := by
  refine from_zero (f := fun x => x*cosh x - sinh x) (by fun_prop) (by simp) ?_ ht
  intro x hx
  refine ⟨_, ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
    (Real.hasDerivAt_sinh x), ?_⟩
  nlinarith [mul_pos hx (sinh_pos_iff.mpr hx)]

theorem coth_aux {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1+t^2/3)*sinh t - t*cosh t := by
  refine from_zero (f := fun x => (1+x^2/3)*sinh x - x*cosh x)
    (by fun_prop) (by simp) ?_ ht
  intro x hx
  have u := hasDerivAt_id' x
  refine ⟨_, (((((u.pow 2).div_const 3).const_add 1).fun_mul
    (Real.hasDerivAt_sinh x))).fun_sub (u.fun_mul (Real.hasDerivAt_cosh x)), ?_⟩
  norm_num
  nlinarith [mul_nonneg hx.le (lin_aux hx.le)]

theorem err_aux {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t * (cosh t * sinh t) - 2 * (sinh t)^2 + t^2 := by
  have aux : ∀ x : ℝ, 0 ≤ x →
      0 ≤ x * ((sinh x)^2 + (cosh x)^2) + 2*x - 3*(cosh x*sinh x) := by
    intro x hx
    refine from_zero (f := fun y => y * ((sinh y)^2 + (cosh y)^2) +
      2*y - 3*(cosh y*sinh y)) (by fun_prop) (by simp) ?_ hx
    intro y hy
    have u := hasDerivAt_id' y
    have s := Real.hasDerivAt_sinh y
    have c := Real.hasDerivAt_cosh y
    refine ⟨_, ((u.fun_mul ((s.pow 2).fun_add (c.pow 2))).fun_add
      (u.const_mul 2)).fun_sub ((c.fun_mul s).const_mul 3), ?_⟩
    norm_num
    nlinarith [mul_nonneg (sinh_pos_iff.mpr hy).le (lin_aux hy.le), Real.cosh_sq y]
  refine from_zero (f := fun x => x * (cosh x * sinh x) - 2 * (sinh x)^2 + x^2)
    (by fun_prop) (by simp) ?_ ht
  intro x hx
  have u := hasDerivAt_id' x
  have s := Real.hasDerivAt_sinh x
  have c := Real.hasDerivAt_cosh x
  refine ⟨_, ((u.fun_mul (c.fun_mul s)).fun_sub ((s.pow 2).const_mul 2)).fun_add (u.pow 2), ?_⟩
  norm_num
  nlinarith [aux x hx.le]

theorem err_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ err t := by
  have hp := sinh_pos_iff.mpr ht
  rw [err, d, b_h ht]
  field_simp
  nlinarith [err_aux ht.le]

theorem td_small {t : ℝ} (ht : 0 < t) : t*d t ≤ t^2/3 := by
  have hp := sinh_pos_iff.mpr ht
  rw [d]
  field_simp
  nlinarith [coth_aux ht.le]

theorem d_le {t : ℝ} (ht : 0 < t) : d t ≤ 1 := by
  have hp := sinh_pos_iff.mpr ht
  have hx := Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)
  rw [← Real.cosh_sub_sinh t] at hx
  rw [d]
  field_simp
  nlinarith [Real.self_le_sinh_iff.mpr ht.le]

theorem h_le {t : ℝ} (ht : 0 < t) : h t ≤ t := by
  have h1 := lin_aux ht.le
  have h2 : cosh t ≤ Real.exp t := by
    have := Real.sinh_nonneg_iff.mpr ht.le
    rw [Real.cosh_eq, Real.sinh_eq] at *
    linarith
  apply Real.exp_le_exp.mp
  rw [h, Real.exp_log (div_pos (sinh_pos_iff.mpr ht) ht)]
  exact (div_le_iff₀ ht).mpr (by nlinarith)

theorem mono_pos {f : ℝ → ℝ}
    (p : ∀ x : ℝ, 0 < x → ∃ y, HasDerivAt f y x ∧ 0 ≤ y) :
    MonotoneOn f (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro x hx
    obtain ⟨_,hy,_⟩ := p x hx
    exact hy.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_,hy,_⟩ := p x (interior_subset hx)
    exact hy.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_,hy,h0⟩ := p x (interior_subset hx)
    rwa [hy.deriv]

theorem h_lip {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    h y - h x ≤ y - x := by
  have hm : MonotoneOn (fun t => t - h t) (Ioi 0) := by
    apply mono_pos
    intro t ht
    exact ⟨_, (hasDerivAt_id' t).fun_sub (h_deriv ht), sub_nonneg.mpr (d_le ht)⟩
  have he : x - h x ≤ y - h y := hm hx (hx.trans_le hxy) hxy
  linarith

theorem h_quadratic {t : ℝ} (ht : 0 < t) : h t ≤ t^2/6 := by
  have hm : MonotoneOn (fun x => x^2/6 - h x) (Ioi 0) := by
    apply mono_pos
    intro x hx
    refine ⟨_, (((hasDerivAt_id' x).pow 2).div_const 6).fun_sub (h_deriv hx), ?_⟩
    norm_num
    apply (mul_le_mul_iff_right₀ hx).mp
    nlinarith [td_small hx]
  by_contra! hn
  let x := (h t - t^2/6)/2
  have hx : 0 < x := by unfold x; linarith
  have hxt : x ≤ t := by unfold x; nlinarith [h_le ht]
  have e : x^2/6 - h x ≤ t^2/6 - h t := hm hx ht hxt
  have hxe : 2*x = h t - t^2/6 := by unfold x; ring
  nlinarith [h_le hx]

theorem cubic {t : ℝ} (ht : 0 ≤ t) : t+t^3/6 ≤ sinh t := by
  have aux : ∀ x : ℝ, 0 ≤ x → 0 ≤ cosh x - 1 - x^2/2 := by
    intro x hx
    refine from_zero (f := fun u => cosh u - 1 - u^2/2) (by fun_prop) (by simp) ?_ hx
    intro y hy
    refine ⟨_, ((Real.hasDerivAt_cosh y).sub_const 1).fun_sub
      (((hasDerivAt_id' y).pow 2).div_const 2), ?_⟩
    norm_num
    linarith [self_le_sinh_iff.mpr hy.le]
  apply sub_nonneg.mp
  refine from_zero (f := fun x => sinh x - (x+x^3/6)) (by fun_prop) (by simp) ?_ ht
  intro x hx
  have u := hasDerivAt_id' x
  refine ⟨_, (Real.hasDerivAt_sinh x).fun_sub (u.fun_add ((u.pow 3).div_const 6)), ?_⟩
  norm_num
  linarith [aux x hx.le]

theorem strict_gain {t : ℝ} (ht : 0 < t) : 1+t^2/3 < Real.exp (2*h t) := by
  rw [exp_h ht]
  have hs : 1+t^2/6 ≤ sinh t/t := (le_div_iff₀ ht).mpr (by linarith [cubic ht.le])
  have hu : (1+t^2/6)^2 ≤ (sinh t/t)^2 := by gcongr
  linarith [show 0 < t^4 by positivity]

theorem err_small {t : ℝ} (ht : 0 < t) : err t ≤ t^4 := by
  have e := strict_gain ht
  have he : Real.exp (-2*h t) ≤ 1 - t^2/3 + t^4/9 := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    calc
      _ ≤ 1 / (1+t^2/3) := one_div_le_one_div_of_le (by positivity) e.le
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith [show 0 ≤ t^6 by positivity])
  unfold err b
  linarith [td_small ht, show 0 ≤ t^4 by positivity]

theorem err_large {t : ℝ} (ht : 0 < t) : err t ≤ t := by
  have hb := b_mono (h_pos ht)
  have hz : b 0 = 0 := by simp [b]
  unfold err
  nlinarith [d_le ht]

theorem b_change (x v : ℝ) :
    b (x+v) - b x = Real.exp (-2*x) * b v := by
  unfold b
  rw [mul_add, Real.exp_add]
  ring

theorem b_gain {t v : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) : v/4 ≤ b (h t+v) - b (h t) := by
  rw [b_change]
  have h1 : 1/2 ≤ Real.exp (-2*h t) := by
    have hx : Real.exp (2*h t) ≤ 2 := by
      have hx : 2*h t ≤ 1/2 := by nlinarith [h_quadratic ht]
      have hb := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
      exact (Real.exp_le_exp.mpr hx).trans (by norm_num at hb; exact hb)
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hx
  have h2 : v/2 ≤ b v := by
    unfold b
    rw [neg_mul, Real.exp_neg, ← one_div]
    have : 1/Real.exp (2*v) ≤ 1/(2*v+1) :=
      one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
    have hb : 1/(2*v+1) ≤ 1-v/2 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  nlinarith [mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le]

end Fill


