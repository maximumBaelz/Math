import ModularIndexCount
import DomainIndex
import Mathlib.Algebra.BigOperators.Intervals

/-! Counting the sheets in the principal modular cover. -/
set_option autoImplicit false
noncomputable section
open CongruenceSubgroup
namespace Fill.Surface

open SLCount

variable {N p k : ℕ}

theorem gamma_index_jordan (hn : 0 < N) : (Gamma N).index = N * jordan N := by
  rw [gamma_index_primitive hn, mul_comm]
  rfl

theorem gamma_index_prime_pow (hp : p.Prime) (hk : 0 < k) :
    (Gamma (p^k)).index = p^k * ((p^k)^2 - (p^(k-1))^2) := by
  rw [gamma_index_jordan (pow_pos hp.pos k), jordan_prime_pow hp hk]

theorem gamma_index_prime (hp : p.Prime) : (Gamma p).index = p * (p^2 - 1) := by
  rw [gamma_index_jordan hp.pos, jordan_prime hp]

/-- Index before identifying the two central signs. -/
theorem gamma_index_formula (hn : 0 < N) :
    ((Gamma N).index : ℝ) = (N:ℝ)^3 * ∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)^2) := by
  rw [gamma_index_jordan hn, Nat.cast_mul, jordan_product N hn]
  ring

namespace SLCount

/-- Multiplying over all integers from two to N gives a telescoping lower bound. -/
theorem telescope (hn : 0 < N) :
    ∏ j ∈ Finset.Icc 2 N, (1 - 1/(j:ℝ)^2) = ((N:ℝ) + 1) / (2*N) := by
  have h : 1 ≤ N := hn
  clear hn
  induction N, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n+1), ih, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem product_bounds (hn : 0 < N) :
    (1:ℝ)/2 < ∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)^2) ∧
      (∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)^2)) ≤ 1 := by
  have hs : N.primeFactors ⊆ Finset.Icc 2 N := fun _ hp =>
    Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      Nat.le_of_mem_primeFactors hp⟩
  have hn₀ (j : ℕ) (hj : j ∈ Finset.Icc 2 N) : 0 ≤ 1 - 1/(j:ℝ)^2 := by
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  have hu (j : ℕ) : 1 - 1/(j:ℝ)^2 ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨lt_of_lt_of_le ?_ (Finset.prod_le_prod_of_subset_of_le_one₀ hs hn₀
    (fun j _ _ => hu j)), Finset.prod_le_one₀ (fun j hj => hn₀ j (hs hj)) (fun j _ => hu j)⟩
  rw [telescope hn, lt_div_iff₀ (by positivity)]
  linarith

end SLCount

theorem gamma_index_bounds (hn : 0 < N) :
    (N:ℝ)^3 / 2 < (Gamma N).index ∧ ((Gamma N).index : ℝ) ≤ (N:ℝ)^3 := by
  rw [gamma_index_formula hn]
  obtain ⟨hl, hu⟩ := product_bounds hn
  rw [← mul_one_div]
  exact ⟨mul_lt_mul_of_pos_left hl (by positivity), mul_le_of_le_one_right (by positivity) hu⟩

theorem gamma_index_nat_bounds (hn : 0 < N) :
    N^3 < 2 * (Gamma N).index ∧ (Gamma N).index ≤ N^3 := by
  obtain ⟨hl, hu⟩ := gamma_index_bounds hn
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm] at hl
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- The projective degree d_N for N > 2. -/
theorem sheets_formula (hn : 2 < N) :
    (Nat.card (Sheets N) : ℝ) =
      (N:ℝ)^3 * (∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)^2)) / 2 := by
  rw [← gamma_index_formula (by omega : 0 < N), ← twice_card_sheets hn, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

theorem sheets_prime (hp : p.Prime) (hn : 2 < p) :
    2 * Nat.card (Sheets p) = p * (p^2 - 1) :=
  (twice_card_sheets hn).trans (gamma_index_prime hp)

theorem sheets_bounds (hn : 2 < N) :
    N^3 < 4 * Nat.card (Sheets N) ∧ 2 * Nat.card (Sheets N) ≤ N^3 := by
  have h := gamma_index_nat_bounds (show 0 < N by omega)
  rw [← twice_card_sheets hn] at h
  omega

/-- For levels above two the number of primitive rows is even. -/
theorem SLCount.jordan_even : ∀ m : ℕ, 2 < m → Even (jordan m) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp hk h
    have hsum := jordan_prime_pow_add hp hk
    rw [jordan_prime_pow hp hk, Nat.even_sub' (by omega),
      Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0), Nat.odd_pow_iff (by decide : (2:ℕ) ≠ 0),
      Nat.odd_pow_iff hk.ne']
    by_cases he : k = 1
    · subst k
      rw [pow_one] at h
      exact iff_of_true (hp.eq_two_or_odd'.resolve_left h.ne') (by simp)
    · exact (Nat.odd_pow_iff (by omega : k - 1 ≠ 0)).symm
  · simp
  · simp
  · intro m n hm hn h ih₁ ih₂ _
    rw [jordan_mul h, Nat.even_mul]
    by_cases ht : 2 < m
    · exact Or.inl (ih₁ ht)
    · refine Or.inr (ih₂ ?_)
      by_contra h'
      rw [show m = 2 by omega, show n = 2 by omega] at h
      exact (by decide : ¬ Nat.Coprime 2 2) h

/-- This is the integral sheet count used when dividing by the cusp width. -/
theorem sheets_eq_jordan (hn : 2 < N) : Nat.card (Sheets N) = N * (jordan N / 2) := by
  obtain ⟨m, he⟩ := even_iff_two_dvd.mp (jordan_even N hn)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice_card_sheets hn, gamma_index_jordan (by omega), he, Nat.mul_div_cancel_left _ (by decide)]
  ring

theorem level_dvd_sheets (hn : 2 < N) : N ∣ Nat.card (Sheets N) := by
  rw [sheets_eq_jordan hn]
  exact dvd_mul_right _ _

end Fill.Surface
