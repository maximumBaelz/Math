import GenusGrowthBase

/-! The sheet formula takes integer values at the levels considered here. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface
namespace SLCount

private lemma prime_factor_dvd {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) :
    24 ∣ p^2 - 1 := by
  have hc : p.Coprime 24 := by
    rw [show (24:ℕ) = 2^3*3 by decide, Nat.coprime_mul_iff_right,
      Nat.coprime_pow_right_iff (by decide : 0 < 3), hp.coprime_iff_not_dvd,
      hp.coprime_iff_not_dvd]
    exact ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
  have hu : ∀ x : ZMod 24, x.val.Coprime 24 → x^2 = 1 := by decide
  have he := hu (p : ZMod 24) (by rwa [ZMod.val_natCast, ZMod.coprime_mod_iff_coprime])
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hp.one_le),
    Nat.cast_pow, Nat.cast_one, he, sub_self]

private lemma twentyFour_dvd_jordan_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : 5 ≤ p^k) : 24 ∣ jordan (p^k) := by
  have he : jordan (p^k) = (p^(k-1))^2 * (p^2-1) := by
    rw [jordan_prime_pow hp hk, Nat.mul_sub, ← mul_pow, ← pow_succ, Nat.sub_add_cancel hk, mul_one]
  rw [he]
  by_cases h5 : 5 ≤ p
  · exact dvd_mul_of_dvd_right (prime_factor_dvd hp h5) _
  have hp2 := hp.two_le
  rcases (show p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl|rfl|rfl
  · have hk2 : 2 ≤ k-1 := by
      by_contra hf
      have hu := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : k ≤ 2)
      omega
    apply dvd_trans (by decide : 24 ∣ ((2:ℕ)^2)^2 * (2^2 - 1))
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (pow_dvd_pow 2 hk2) 2) dvd_rfl
  · have hk1 : 1 ≤ k-1 := by
      by_contra hf
      have hu := pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) (by omega : k ≤ 1)
      omega
    apply dvd_trans (by decide : 24 ∣ ((3:ℕ)^1)^2 * (3^2 - 1))
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (pow_dvd_pow 3 hk1) 2) dvd_rfl
  · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)

theorem twentyFour_dvd_jordan : ∀ N : ℕ, 5 ≤ N → 24 ∣ jordan N := by
  apply Nat.recOnPosPrimePosCoprime
  · exact fun _ _ hp hk => twentyFour_dvd_jordan_prime_pow hp hk
  · simp
  · simp
  · intro m n hm hn h ih₁ ih₂ _
    rw [jordan_mul h]
    by_cases hm5 : 5 ≤ m
    · exact dvd_mul_of_dvd_left (ih₁ hm5) _
    by_cases hn5 : 5 ≤ n
    · exact dvd_mul_of_dvd_right (ih₂ hn5) _
    have h₂ : jordan 2 = 3 := (jordan_prime Nat.prime_two).trans (by decide)
    have h₃ : jordan 3 = 8 := (jordan_prime Nat.prime_three).trans (by decide)
    have h₄ : jordan 4 = 12 := (jordan_prime_pow Nat.prime_two (by decide : 0 < 2)).trans
      (by decide)
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl|rfl|rfl <;>
      rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl <;>
      simp only [h₂,h₃,h₄] <;> revert h <;> decide

end SLCount

theorem compactGenus_integral {N : ℕ} (hn : 7 ≤ N) :
    compactGenus N = ((1 + (SLCount.jordan N / 24) * (N-6) : ℕ) : ℝ) := by
  obtain ⟨m, he⟩ := SLCount.twentyFour_dvd_jordan N (by omega)
  have hhalf : SLCount.jordan N / 2 = 12*m := by omega
  have hwhole : SLCount.jordan N / 24 = m := by omega
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [compactGenus, sheets_eq_jordan (by omega), hhalf, hwhole]
  push_cast [Nat.cast_sub (show 6 ≤ N by omega)]
  field_simp

end Fill.Surface
