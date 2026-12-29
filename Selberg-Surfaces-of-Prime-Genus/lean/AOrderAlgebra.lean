import Geometry
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Rational quaternion algebras in Hilbert symbol coordinates.

Extension of scalars here is coefficientwise in the basis 1, i, j, ij,
with i² = a, j² = b and ji = −ij.  Ramification at p is the absence of
zero divisors in this algebra over ℚ_p.  The reduced trace is not extra
data on the order. We derive its integrality for norm-one elements. -/

set_option autoImplicit false
noncomputable section
namespace Selberg
namespace QuaternionOrder

abbrev Rational (a b : ℚ) := QuaternionAlgebra ℚ a 0 b

abbrev Extended (K : Type) [Field K] (a b : ℚ) :=
  QuaternionAlgebra K (a : K) 0 (b : K)

variable {a b : ℚ} (K : Type) [Field K] [CharZero K]

/-- The canonical scalar-extension map, as a ring homomorphism. -/
def extend : Rational a b →+* Extended K a b where
  toFun x := ⟨x.re, x.imI, x.imJ, x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] theorem extend_scalar (x : ℚ) :
    extend K (algebraMap ℚ (Rational a b) x) = algebraMap K (Extended K a b) (x : K) := by
  simp [extend, QuaternionAlgebra.algebraMap_eq]

theorem extend_injective : Function.Injective (extend (a := a) (b := b) K) := by
  intro x y h
  ext
  · exact Rat.cast_injective (congrArg QuaternionAlgebra.re h : (x.re : K) = (y.re : K))
  · exact Rat.cast_injective (congrArg QuaternionAlgebra.imI h : (x.imI : K) = (y.imI : K))
  · exact Rat.cast_injective (congrArg QuaternionAlgebra.imJ h : (x.imJ : K) = (y.imJ : K))
  · exact Rat.cast_injective (congrArg QuaternionAlgebra.imK h : (x.imK : K) = (y.imK : K))

/-- Scalarity over an extension descends because all three pure coordinates vanish. -/
theorem scalar_descends {u : Rational a b} (z : K)
    (h : extend K u = algebraMap K (Extended K a b) z) :
    u = algebraMap ℚ (Rational a b) u.re := by
  apply extend_injective K
  rw [extend_scalar]
  have hz : (u.re : K) = z := congrArg QuaternionAlgebra.re h
  rwa [hz]

def IsOrder (O : Subalgebra ℤ (Rational a b)) : Prop :=
  Module.Finite ℤ O ∧ Submodule.span ℚ (O : Set (Rational a b)) = ⊤

def IsMaximalOrder (O : Subalgebra ℤ (Rational a b)) : Prop :=
  IsOrder O ∧ ∀ P : Subalgebra ℤ (Rational a b), IsOrder P → O ≤ P → P = O

/-- A finite ℤ-subalgebra contains no rational scalars other than integers. -/
theorem integral_scalar {O : Subalgebra ℤ (Rational a b)} (hO : Module.Finite ℤ O)
    (c : ℚ) (hc : algebraMap ℚ (Rational a b) c ∈ O) :
    ∃ t : ℤ, (t : ℚ) = c := by
  let f := IsScalarTower.toAlgHom ℤ ℚ (Rational a b)
  have hf : Function.Injective f := (algebraMap ℚ (Rational a b)).injective
  have h : IsIntegral ℤ (f c) :=
    IsIntegral.map O.val (IsIntegral.of_finite ℤ (⟨_, hc⟩ : O))
  exact IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff f hf).mp h)

theorem add_conjugate (u : Rational a b) :
    u + star u = algebraMap ℚ (Rational a b) (2 * u.re) := by
  rw [QuaternionAlgebra.self_add_star', zero_mul, add_zero]
  rfl

/-- On an order unit of norm one the reduced characteristic equation is
u² − trd(u) u + 1 = 0. -/
theorem unit_characteristic (u : Rational a b) (hu : star u * u = 1) :
    u ^ 2 - algebraMap ℚ (Rational a b) (2 * u.re) * u + 1 = 0 := by
  rw [← add_conjugate, add_mul, hu, sq]
  abel

/-- The rational trace on a unit agrees with an actual integer because
its conjugate is also in the order. -/
theorem integral_reduced_trace {O : Subalgebra ℤ (Rational a b)}
    (hO : Module.Finite ℤ O) (u : Rational a b) (hu : u ∈ O) (hs : star u ∈ O) :
    ∃ t : ℤ, (t : ℚ) = 2 * u.re :=
  integral_scalar hO _ (by rw [← add_conjugate]; exact O.add_mem hu hs)

end QuaternionOrder
end Selberg

