import Mathlib
import ESFrobenius

/-! A local norm at each prime dividing the order of inertia. -/
set_option autoImplicit false
noncomputable section
namespace NumberFieldES.TateAction

variable {ℓ n c : ℕ} [Fact ℓ.Prime]

open Polynomial in
private theorem neg_square (ℓ c : ℕ) [Fact ℓ.Prime]
    (h : ‖((c+1 : ℕ) : ℤ_[ℓ])‖ < ‖(2 : ℤ_[ℓ])‖^2) :
    ∃ x : ℚ_[ℓ], x^2 = -(c : ℚ_[ℓ]) := by
  let g : Polynomial ℤ_[ℓ] := X^2 + C (c : ℤ_[ℓ])
  have h' : ‖g.aeval (1 : ℤ_[ℓ])‖ < ‖g.derivative.aeval (1 : ℤ_[ℓ])‖ ^ 2 := by
    simpa [g, derivative_X_pow, add_comm, one_add_one_eq_two] using h
  obtain ⟨x,hx,_⟩ := hensels_lemma h'
  have hroot : x^2 = -(c : ℤ_[ℓ]) := eq_neg_of_add_eq_zero_left (by simpa [g] using hx)
  exact ⟨x, congrArg (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) hroot⟩

private theorem odd_neg_square (ho : Odd ℓ) (hc : ℓ ∣ c+1) :
    ∃ x : ℚ_[ℓ], x^2 = -(c : ℚ_[ℓ]) := by
  apply neg_square
  have h2 : ‖(2 : ℤ_[ℓ])‖ = 1 := by
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := ℓ) (n := 2)).mpr
      (Nat.coprime_two_right.mpr ho)
  rw [h2,one_pow]
  exact PadicInt.norm_natCast_lt_one_iff.mpr hc

private theorem dyadic_neg_square (hc : 8 ∣ c+1) :
    ∃ x : ℚ_[2], x^2 = -(c : ℚ_[2]) := by
  apply neg_square
  have h8 : (2^3 : ℤ) ∣ ((c+1 : ℕ) : ℤ) := by exact_mod_cast hc
  have h := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr h8
  have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
  rw [h2]
  rw [Int.cast_natCast] at h
  exact lt_of_le_of_lt h (by norm_num)

private theorem dyadic_sum (hc : 4 ∣ c+1) :
    ∃ x y : ℚ_[2], x^2+y^2 = -(c : ℚ_[2]) := by
  by_cases h : 8 ∣ c+1
  · obtain ⟨x,hx⟩ := dyadic_neg_square h
    exact ⟨x,0,by simp [hx]⟩
  obtain ⟨x,hx⟩ := dyadic_neg_square (c := c+4) (by omega)
  refine ⟨x,2,?_⟩
  rw [hx]
  push_cast
  ring

private theorem trace_at_four {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 4) :
    ζ + ζ⁻¹ = 0 := by
  have h : ζ^2 = -1 := by
    apply (sq_eq_one_iff.mp (show (ζ^2)^2 = 1 from by rw [← pow_mul]; exact hζ.pow_eq_one)).resolve_left
    exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  apply mul_right_cancel₀ (hζ.ne_zero (by decide))
  rw [add_mul, inv_mul_cancel₀ (hζ.ne_zero (by decide))]
  linear_combination h

theorem norm_at_divisor (hn : ESFrobenius.obstructionOrder n)
    (hd : ℓ ∣ n) (hc : n ∣ c+1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {E : Subfield ℂ} {t : E}
    (hs : (t : ℂ) = ζ + ζ⁻¹)
    (L : Type) [Field L] [Algebra ℚ_[ℓ] L] [Algebra E L] :
    ∃ a b : L, a^2 + a*b*algebraMap E L t + b^2 = -(c : L) := by
  have hℓ : ℓ.Prime := Fact.out
  rcases hn with ⟨hn,ho⟩ | rfl
  · have h : ℓ = n := (Nat.prime_dvd_prime_iff_eq hℓ hn).mp hd
    obtain ⟨x,hx⟩ := odd_neg_square (ℓ := ℓ) (h.symm ▸ ho) (hd.trans hc)
    refine ⟨algebraMap ℚ_[ℓ] L x,0,?_⟩
    simpa using congrArg (algebraMap ℚ_[ℓ] L) hx
  · have h : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
      (hℓ.dvd_of_dvd_pow (show ℓ ∣ 2^2 from hd))
    subst ℓ
    have ht : t = 0 := Subtype.ext (hs.trans (trace_at_four hζ))
    obtain ⟨x,y,hxy⟩ := dyadic_sum hc
    refine ⟨algebraMap ℚ_[2] L x,algebraMap ℚ_[2] L y,?_⟩
    simpa [ht] using congrArg (algebraMap ℚ_[2] L) hxy

end NumberFieldES.TateAction
