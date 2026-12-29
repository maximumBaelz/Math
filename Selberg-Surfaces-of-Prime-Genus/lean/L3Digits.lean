import TheoremB

/-! Rational bounds for the coefficient 45 L(2, χ₋₃) / 4.

The block at x = 3 n has numerator 2 x + 3. The difference of successive
values of 1 / (3 (x² + d)) has the same numerator. With d = 2 the new
denominator exceeds the original by 18, and with d = 399/200 it is smaller
for all n ≥ 14. This permits a check of eight digits with fourteen blocks. -/

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace Fill
namespace L3Digits

private def approxTail (d : ℝ) (k : ℕ) : ℝ :=
  1 / (3 * ((3*((k:ℝ)+14))^2 + d))

private lemma bounds (k : ℕ) :
    approxTail 2 k - approxTail 2 (k+1) ≤ block (k+14) ∧
    block (k+14) ≤ approxTail (399/200) k - approxTail (399/200) (k+1) := by
  let x := 3*((k:ℝ)+14)
  have hx : 42 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx' : 0 ≤ x := by linarith
  have hb : block (k+14) = (2*x+3) / ((x+1)^2 * (x+2)^2) := by
    unfold block x
    push_cast
    field_simp
    ring
  have he (d : ℝ) (hd : 0 < d) :
      approxTail d k - approxTail d (k+1) =
        (2*x+3) / ((x^2+d) * ((x+3)^2+d)) := by
    have hk : 3*(((k+1:ℕ):ℝ)+14) = x+3 := by unfold x; push_cast; ring
    unfold approxTail
    rw [hk]
    change 1 / (3 * (x^2+d)) - 1 / (3 * ((x+3)^2+d)) = _
    field_simp
    ring
  rw [hb, he 2 (by norm_num), he (399/200) (by norm_num)]
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith

private lemma sub_limit (d : ℝ) (hd : 0 < d) :
    Tendsto (fun k => approxTail d 0 - approxTail d k) atTop (𝓝 (approxTail d 0)) := by
  have h : Tendsto (approxTail d) atTop (𝓝 0) := by
    unfold approxTail
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  simpa only [sub_zero] using (tendsto_const_nhds (x := approxTail d 0)).sub h

private lemma tail_bounds :
    approxTail 2 0 ≤ ∑' k : ℕ, block (k+14) ∧
    ∑' k : ℕ, block (k+14) ≤ approxTail (399/200) 0 := by
  have h := ((summable_nat_add_iff 14).mpr L₃_series.1).hasSum.tendsto_sum_nat
  constructor
  · apply le_of_tendsto_of_tendsto' (sub_limit 2 (by norm_num)) h
    intro n
    rw [← Finset.sum_range_sub']
    exact Finset.sum_le_sum fun k _ => (bounds k).1
  · apply le_of_tendsto_of_tendsto' h (sub_limit (399/200) (by norm_num))
    intro n
    rw [← Finset.sum_range_sub']
    exact Finset.sum_le_sum fun k _ => (bounds k).2

set_option maxHeartbeats 600000 in
theorem interval : 8.78965214 < 45 * L₃ / 4 ∧ 45 * L₃ / 4 < 8.78965215 := by
  rw [L₃, ← L₃_series.1.sum_add_tsum_nat_add 14]
  constructor
  · refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right tail_bounds.1 _) (by norm_num)) (by norm_num))
    norm_num [Finset.sum_range_succ, block, approxTail]
  · refine lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right tail_bounds.2 _) (by norm_num)) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, block, approxTail]

end L3Digits
end Fill
