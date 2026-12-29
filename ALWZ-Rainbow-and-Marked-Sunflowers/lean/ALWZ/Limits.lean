import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Converting finite counting bounds to uniform probability estimates

The same threshold in the width works for every family size `N` and
every positive number `L` of equally likely outcomes.
-/

namespace ALWZ

/-- A failure count over all choices of the distinguished set and the random outcome. -/
theorem high_probability {a : ℕ} (ha : 1 ≤ a) :
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w N L M : ℕ, w₀ ≤ w → (2*a)^w ≤ N →
      0 < L → M ≤ a^w * L → (M : ℝ) / ((N : ℝ) * L) < ε := by
  intro ε hε
  obtain ⟨w₀, hw₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨w₀, ?_⟩
  intro w N L M hw hN hL hM
  have h₂ : 1 / ε < (2 : ℝ)^w :=
    hw₀.trans (by exact_mod_cast hw.trans_lt w.lt_two_pow_self)
  have h₁ : (1 : ℝ) < ε * 2^w := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp h₂
  have hA : (0 : ℝ) < (a : ℝ)^w := by
    exact_mod_cast pow_pos (show 0 < a from ha) w
  have hB : (2 : ℝ)^w * (a : ℝ)^w ≤ (N : ℝ) := by
    rw [mul_pow] at hN
    exact_mod_cast hN
  have hF : (a : ℝ)^w < ε * N := calc
    (a : ℝ)^w = 1 * (a : ℝ)^w := (one_mul _).symm
    _ < ε * 2^w * (a : ℝ)^w := mul_lt_mul_of_pos_right h₁ hA
    _ ≤ ε * N := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hB hε.le
  have hN' : (0 : ℝ) < N :=
    (mul_pos (pow_pos (by exact zero_lt_two) w) hA).trans_le hB
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply (div_lt_iff₀ (mul_pos hN' hL')).mpr
  rw [← mul_assoc]
  exact lt_of_le_of_lt (by exact_mod_cast hM) (mul_lt_mul_of_pos_right hF hL')

/-- A failure count over the random outcomes alone. -/
theorem high_rainbow {a : ℕ} (ha : 1 ≤ a) :
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w N L M : ℕ, w₀ ≤ w → (2*a)^w ≤ N →
      0 < L → N*M ≤ a^w * L → (M : ℝ) / L < ε := by
  intro ε hε
  obtain ⟨w₀, h⟩ := high_probability ha ε hε
  refine ⟨w₀, ?_⟩
  intro w N L M hw hN hL hM
  have hN₀ : 0 < N :=
    lt_of_lt_of_le (pow_pos (Nat.mul_pos (by decide) (show 0 < a from ha)) w) hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN₀.ne'
  simpa only [Nat.cast_mul, mul_div_mul_left _ _ hN'] using
    h w N L (N*M) hw hN hL hM

end ALWZ
