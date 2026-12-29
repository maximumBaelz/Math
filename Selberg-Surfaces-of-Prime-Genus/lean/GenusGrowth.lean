import GenusGrowthIntegral
import RankinConsequences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Growth in the genus parameter and a certified numerical instance. -/
set_option autoImplicit false
noncomputable section
open Real Filter Asymptotics
namespace Fill.Surface

theorem compactGenus_tendsto : Tendsto compactGenus atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ (h.atTop_div_const (by norm_num : (0:ℝ) < 336))
  filter_upwards [eventually_ge_atTop 7] with n hn using (compactGenus_cubic hn).1.le

theorem compactGenus_theta :
    compactGenus =Θ[atTop] (fun n : ℕ => (n:ℝ)^3) := by
  constructor
  · apply IsBigO.of_bound (1/24)
    filter_upwards [eventually_ge_atTop 7] with n hn
    have hp : 0 < compactGenus n := lt_trans (by norm_num) (compactGenus_gt_two hn)
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity)]
    linarith [(compactGenus_cubic hn).2]
  · apply IsBigO.of_bound 336
    filter_upwards [eventually_ge_atTop 7] with n hn
    have hp : 0 < compactGenus n := lt_trans (by norm_num) (compactGenus_gt_two hn)
    rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity)]
    linarith [(compactGenus_cubic hn).1]

/-- The explicit increment in the lower bound is of order g_N^(-2/3). -/
theorem gain_theta :
    (fun n : ℕ => 45 * L₃ / (4*(n:ℝ)^2)) =Θ[atTop]
      (fun n => compactGenus n ^ (-2/3:ℝ)) := by
  have he : (fun n : ℕ => 45 * L₃ / (4*(n:ℝ)^2)) =
      fun n : ℕ => (45*L₃/4) * (((n:ℝ)^3)^(-2/3:ℝ)) := by
    funext n
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n),
      show ((3:ℕ):ℝ) * (-2/3:ℝ) = -(2:ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
    ring
  have hp : 0 < 45*L₃/4 := by have := L₃_series.2; positivity
  rw [he, isTheta_const_mul_left hp.ne']
  refine IsTheta.rpow ?_ ?_ compactGenus_theta.symm
  · exact Eventually.of_forall fun n => (show (0:ℝ) ≤ (n:ℝ)^3 by positivity)
  · filter_upwards [eventually_ge_atTop 7] with n hn
    exact le_trans (by norm_num : (0:ℝ) ≤ 2) (compactGenus_gt_two hn).le

/-- The first five positive blocks already suffice at level 101. -/
theorem L₃_lower : 77983/100000 < L₃ := by
  have hb (n : ℕ) : 0 ≤ block n := by
    unfold block
    apply sub_nonneg.mpr
    gcongr
    norm_num
  refine lt_of_lt_of_le ?_ (L₃_series.1.sum_le_tsum (Finset.range 5) (fun n _ => hb n))
  norm_num [Finset.sum_range_succ, block]

theorem gain_101 : (0.25086:ℝ) < 1/4 + 45*L₃/(4*(101:ℝ)^2) := by
  linarith [L₃_lower]

theorem filledGap_101 {F : X → ℝ} (h : Uniformized 101 F)
    (hg : 1/4 ≤ cuspGap (area 101) 101) :
    (0.25086:ℝ) < filledGap (area 101) (by decide : 7 ≤ 101) h := by
  have hh := (quantitative_B_exact (by decide : 7 ≤ 101) h).2.2.2 hg
  push_cast at hh
  exact gain_101.trans hh

end Fill.Surface
