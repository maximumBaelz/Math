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

variable {N : ℕ}

theorem period (hn : 0 < N) {z w : ℍ} (h : qcoord N z = qcoord N w) : u z = u w := by
  obtain ⟨n,hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hA : (A N:ℂ) * (N:ℂ) = 2 * (π:ℂ) := by
    have ha : A N * N = 2*π := by
      have hN : (N:ℝ) ≠ 0 := by positivity
      unfold A
      field_simp
    exact_mod_cast ha
  have hc : Complex.I * (A N:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (A_pos hn).ne')
  have e : z = T ^ (n*N : ℤ) • w := by
    apply UpperHalfPlane.ext
    rw [coe_T_zpow_smul_eq]
    push_cast
    apply mul_left_cancel₀ hc
    rw [hn']
    linear_combination -((n:ℂ)*Complex.I)*hA
  rw [e, invariant]

def arg (N : ℕ) (a w : ℂ) :=
  (Complex.log (w/a) + Complex.log a)/(Complex.I * (A N:ℂ))

theorem arg_inv (hn : 0 < N) {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) :
    Complex.exp (Complex.I * (A N:ℂ) * arg N a w) = w := by
  have hc : Complex.I * (A N:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (A_pos hn).ne')
  rw [arg,mul_div_cancel₀ _ hc,Complex.exp_add,Complex.exp_log (div_ne_zero hw ha),
    Complex.exp_log ha,div_mul_cancel₀ _ ha]

theorem arg_pos (hn : 0 < N) {a w : ℂ} (ha : a ≠ 0) (hw : w ≠ 0) (h : ‖w‖ < 1) :
    0 < (arg N a w).im := by
  have e := congrArg norm (arg_inv hn ha hw)
  rw [Complex.norm_exp] at e
  have ht := Real.exp_lt_one_iff.mp (e.trans_lt h)
  simp [Complex.mul_re,Complex.mul_im] at ht
  nlinarith [A_pos hn]

def chart (N : ℕ) (w : ℂ) := if w = 0 then 1 else ext (arg N 1 w)

theorem agrees (hn : 0 < N) (z : ℍ) : chart N (qcoord N z) = u z := by
  have hq : qcoord N z ≠ 0 := Complex.exp_ne_zero _
  have hb : ‖qcoord N z‖ < 1 := by
    rw [q_norm,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos (A_pos hn) z.im_pos)
  let v : ℍ := ⟨arg N 1 (qcoord N z),arg_pos hn one_ne_zero hq hb⟩
  have he : qcoord N v = qcoord N z := arg_inv hn one_ne_zero hq
  simpa only [chart,hq,↓reduceIte] using
    (show ext (arg N 1 (qcoord N z)) = u z from (extend_eq v).trans (period hn he))

theorem chart_smooth (hn : 0 < N) : ContDiffOn ℝ ∞ (chart N) (ball 0 1) := by
  intro a ha
  apply ContDiffAt.contDiffWithinAt
  by_cases h : a = 0
  · subst a
    apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (Real.exp_pos (-(A N*3))),
      Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with w hw hb
    by_cases hw0 : w = 0
    · simp [chart, hw0]
    rw [mem_ball,dist_zero_right] at hw hb
    let v : ℍ := ⟨arg N 1 w,arg_pos hn one_ne_zero hw0 hb⟩
    have he : qcoord N v = w := arg_inv hn one_ne_zero hw0
    rw [← he, q_norm, Real.exp_lt_exp] at hw
    have hy : 3 < v.im := by nlinarith [A_pos hn]
    rw [← he,agrees hn,high v (by linarith)]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · have hi : ContDiffAt ℂ ∞ (arg N a) a := by
      have he : a/a ∈ Complex.slitPlane := by rw [div_self h]; simp
      have hlog : ContDiffAt ℂ ∞ (fun w => Complex.log (w/a)) a :=
        (Complex.contDiffAt_log he).comp (f := fun w => w/a) a (contDiffAt_id.div_const a)
      exact (hlog.add contDiffAt_const).div_const _
    have hb : ‖a‖ < 1 := by simpa [mem_ball] using ha
    have he := regular.contDiffAt (Lift.openH.mem_nhds
      (show arg N a a ∈ Lift.H from arg_pos hn h h hb))
    apply (he.comp a (hi.restrict_scalars ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds ha, isOpen_ne.mem_nhds h] with w hw hw'
    let v : ℍ := ⟨arg N a w,arg_pos hn h hw' (by simpa [mem_ball] using hw)⟩
    have heq : qcoord N v = w := arg_inv hn h hw'
    exact ((congrArg (chart N) heq).symm.trans (agrees hn v)).trans (extend_eq v).symm

theorem good_test (hn : 0 < N) : u ∈ filledTests N := by
  refine ⟨⟨⟨ext,regular,extend_eq⟩,fun g _ z => invariant g z⟩, fun g =>
    ⟨chart N,chart_smooth hn,fun z => (invariant g z).trans (agrees hn z).symm⟩⟩

end Witness
end Surface
end Fill

