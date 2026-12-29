import AOrderAlgebra

/-! The usual ternary Hilbert conic detects the division places. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder

variable (K : Type) [Field K] (a b : ℚ)

/-- The conic z² = a x² + b y² has no K-rational projective point. -/
def ConicAnisotropic : Prop :=
  ∀ z x y : K, z^2 = a * x^2 + b * y^2 → z = 0 ∧ x = 0 ∧ y = 0

theorem conic_nonzero [CharZero K] (h : ConicAnisotropic K a b) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    exact one_ne_zero (h 0 1 0 (by simp [ha])).2.1
  · intro hb
    exact one_ne_zero (h 0 0 1 (by simp [hb])).2.2

theorem norm_formula (u : Extended K a b) :
    (star u * u).re = u.re^2 - a * u.imI^2 - b * (u.imJ^2 - a * u.imK^2) := by
  simp
  ring

/-- The product formula for two binary norms reduces isotropy of the
    four-variable reduced norm to the ternary conic. -/
theorem eq_zero_of_norm_eq_zero (h : ConicAnisotropic K a b) (u : Extended K a b)
    (hu : (star u * u).re = 0) : u = 0 := by
  rw [norm_formula, sub_eq_zero] at hu
  have hd : u.imJ^2 - (a : K) * u.imK^2 = 0 := by
    refine (h (u.re * u.imJ - a * u.imI * u.imK)
      (u.imI * u.imJ - u.re * u.imK) (u.imJ^2 - a * u.imK^2) ?_).2.2
    linear_combination (u.imJ^2 - (a : K) * u.imK^2) * hu
  have hj := h u.imJ u.imK 0 (by simpa using sub_eq_zero.mp hd)
  rw [hd, mul_zero, sub_eq_zero] at hu
  have hr := h u.re u.imI 0 (by simpa using hu)
  exact QuaternionAlgebra.ext hr.1 hr.2.1 hj.1 hj.2.1

theorem domain_iff_conic :
    IsDomain (Extended K a b) ↔ ConicAnisotropic K a b := by
  constructor
  · intro h z x y he
    let u : Extended K a b := ⟨z, x, y, 0⟩
    have hu : star u * u = 0 := by
      rw [QuaternionAlgebra.star_mul_eq_coe, norm_formula]
      simp [u, he]
    have hz : u = 0 := by simpa [mul_eq_zero] using hu
    exact ⟨congrArg QuaternionAlgebra.re hz, congrArg QuaternionAlgebra.imI hz,
      congrArg QuaternionAlgebra.imJ hz⟩
  · intro h
    let : NoZeroDivisors (Extended K a b) := by
      constructor
      intro x y he
      have hm : (star x * x).re • y = 0 := by
        rw [← QuaternionAlgebra.coe_mul_eq_smul, ← QuaternionAlgebra.star_mul_eq_coe,
          mul_assoc, he, mul_zero]
      rcases smul_eq_zero.mp hm with hx | hy
      · exact Or.inl (eq_zero_of_norm_eq_zero K a b h x hx)
      · exact Or.inr hy
    exact NoZeroDivisors.to_isDomain _

end Selberg.QuaternionOrder
