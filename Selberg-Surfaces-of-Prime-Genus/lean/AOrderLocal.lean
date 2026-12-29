import AOrderAlgebra

/-! At a ramified prime the local quaternion algebra is a division ring by
finite dimensionality.  Its reduced trace and characteristic polynomial
are obtained by extension of the rational formulas. -/

set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder

variable {a b : ℚ} {p : ℕ} [Fact p.Prime]

/-- Reduced trace in ramified quaternion coordinates. -/
def localTrace (x : Extended ℚ_[p] a b) : ℚ_[p] := 2 * x.re

theorem local_characteristic (u : Rational a b) (hu : star u * u = 1) (t : ℤ)
    (ht : (t : ℚ) = 2 * u.re) :
    (extend ℚ_[p] u)^2 -
      algebraMap ℚ_[p] (Extended ℚ_[p] a b) (t : ℚ_[p]) * extend ℚ_[p] u + 1 = 0 := by
  have e := unit_characteristic u hu
  rw [← ht] at e
  have h := congrArg (extend ℚ_[p]) e
  simpa only [map_add, map_sub, map_pow, map_mul, extend_scalar, Rat.cast_intCast,
    map_one, map_zero] using h

theorem local_trace_eq (u : Rational a b) (t : ℤ) (ht : (t : ℚ) = 2 * u.re) :
    localTrace (extend ℚ_[p] u) = (t : ℚ_[p]) := by
  change 2 * (u.re : ℚ_[p]) = (t : ℚ_[p])
  exact_mod_cast ht.symm

/-- The division ring structure is induced by absence of zero divisors,
not by adjoining inverses in a larger algebra. -/
def localUnitOfOrder (p : ℕ) [Fact p.Prime] (hp : IsDomain (Extended ℚ_[p] a b))
    (u : Rational a b) (hu : star u * u = 1) (t : ℤ) (ht : (t : ℚ) = 2 * u.re) :
    LocalUnit p t where
  D := Extended ℚ_[p] a b
  div := divisionRingOfFiniteDimensional ℚ_[p] (Extended ℚ_[p] a b)
  alg := inferInstanceAs (Algebra ℚ_[p] (Extended ℚ_[p] a b))
  u := extend ℚ_[p] u
  tr := localTrace
  scalar _ := rfl
  trace_eq := local_trace_eq u t ht
  characteristic := local_characteristic u hu t ht

end Selberg.QuaternionOrder

