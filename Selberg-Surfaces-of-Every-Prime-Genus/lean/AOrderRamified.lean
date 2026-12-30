import AOrderPrimitive

/-! At a prime of simple valuation, a nonsquare unit forces anisotropy. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
variable {p a b : ℕ} [Fact p.Prime]

private theorem square_ratio_zero {z x : ZMod p} (ha : ¬ IsSquare (a : ZMod p))
    (h : z^2 = a * x^2) : z = 0 ∧ x = 0 := by
  have hx : x = 0 := by
    by_contra hx
    apply ha
    rw [isSquare_iff_exists_sq]
    exact ⟨z / x, by rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]⟩
  rw [hx, sq (0 : ZMod p), zero_mul, mul_zero] at h
  exact ⟨sq_eq_zero_iff.mp h, hx⟩

private theorem dvd_of_reduce_zero (z : ℤ_[p]) (h : PadicInt.toZMod z = 0) :
    (p : ℤ_[p]) ∣ z := by
  rwa [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at h

/-- Reduction modulo p forces z and x to vanish there, so y is a unit.
    Then reducing modulo p² contradicts the exact valuation of b. -/
theorem odd_ram (_hp : 2 < p) (ha : ¬ IsSquare (a : ZMod p))
    (hb : p ∣ b) (hb2 : ¬p^2 ∣ b) :
    ConicAnisotropic ℚ_[p] (a:ℚ) (b:ℚ) := by
  by_contra h
  obtain ⟨z, x, y, he, hu⟩ := primitive_triple h
  have hm := congrArg (PadicInt.toZMod : ℤ_[p] →+* ZMod p) he
  rw [map_pow, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr hb, zero_mul, add_zero] at hm
  obtain ⟨hz, hx⟩ := square_ratio_zero ha hm
  have hy : y = 1 := by
    rcases hu with ez | ex | ey
    · simp [ez] at hz
    · simp [ex] at hx
    · exact ey
  rw [hy, one_pow, mul_one] at he
  have hd : (p : ℤ_[p])^2 ∣ (b : ℤ_[p]) := by
    rw [← sub_eq_of_eq_add' he]
    exact dvd_sub (pow_dvd_pow_of_dvd (dvd_of_reduce_zero z hz) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_of_reduce_zero x hx) _) _)
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_natCast, ZMod.natCast_eq_zero_iff] at hd
  exact hb2 hd

end Selberg.QuaternionOrder
