import AOrderTrace
import AOrderReal

/-! Norm-one units inside a real splitting. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
open Matrix
open scoped MatrixGroups

variable {a b : ℚ} (σ : Splitting a b) (O : Subalgebra ℤ (Rational a b))

/-- Trace integrality and conjugation give closure under inverse for every
    finite order. No group structure on its norm-one elements is assumed. -/
def unitMatrices (hO : Module.Finite ℤ O) : Lattice where
  carrier := {g | ∃ u : Rational a b, u ∈ O ∧ star u * u = 1 ∧ realRep σ u = g.val}
  one_mem' := ⟨1, O.one_mem, by simp, (map_one (realRep σ)).trans
    SpecialLinearGroup.coe_one.symm⟩
  mul_mem' := by
    intro g k hg hk
    obtain ⟨u, hu, nu, eu⟩ := hg
    obtain ⟨v, hv, nv, ev⟩ := hk
    refine ⟨u * v, O.mul_mem hu hv, ?_, ?_⟩
    · rw [star_mul, ← mul_assoc, mul_assoc (star v), nu, mul_one, nv]
    · rw [map_mul, eu, ev, SpecialLinearGroup.coe_mul]
  inv_mem' := by
    intro g hg
    obtain ⟨u, hu, nu, eu⟩ := hg
    exact ⟨star u, conjugate_mem hO hu, by rw [star_star, ← star_comm_self', nu],
      realRep_conjugate σ u nu g eu⟩

theorem unitMatrices_realizes (hO : Module.Finite ℤ O) :
    Realizes σ O (unitMatrices σ O hO) := fun _ => Iff.rfl

end Selberg.QuaternionOrder
