import ESArithmeticFrobenius
import ESClosure
import Challenge

/-!
# Absolute Frobenius in the gln conventions

The construction works at every finite place and in arbitrary Galois
extensions, including the extension by the algebraic closure.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace NumberFieldES.Frobenius

open NumberField Polynomial
open scoped Pointwise

/-- The Frobenius existence clause in the upstream dictionary follows
from the arithmetic Frobenius construction in Mathlib. -/
theorem gln_frobenius : ArtinSatoTate.FrobeniusExistsAtEveryPlace := by
  intro F L _ _ _ _ _ v
  obtain ⟨P, σ, hP, hov, hf⟩ := exists_above F L v
  let _ : SMulCommClass Gal(L/F) (𝓞 F) (𝓞 L) := by
    constructor
    intro τ x y
    apply RingOfIntegers.ext
    change τ (algebraMap F L x.val * y.val) = algebraMap F L x.val * τ y.val
    rw [map_mul, AlgEquiv.commutes]
  have hs : σ ∈ MulAction.stabilizer Gal(L/F) P := by
    apply IsArithFrobAt.mem_stabilizer (R := 𝓞 F)
    intro x
    rw [← Ideal.over_def P v.asIdeal]
    exact hf x
  exact ⟨⟨P, hP.isPrime, hov, ⟨σ, hs⟩, hf⟩⟩

open CharactersWithLocalConditions (Fld Qb)
open AbelianMotives.ClassicalResults₂.WeightOneSystems

/-- Uniqueness of the inverse Euler polynomial without the full upstream
existence package. -/
theorem euler_unique {k : Fld} [NumberField k]
    {v : MainClauses.AbelianCuspForms.Place k} {n ℓ : ℕ} [Fact ℓ.Prime]
    {R : Gal(Qb/k) →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)}
    {Q Q' : (PadicAlgCl ℓ)[X]}
    (h : HasEulerFactor R v Q) (h' : HasEulerFactor R v Q') : Q = Q' := by
  obtain ⟨c⟩ := closure_choice ℚ k
  obtain ⟨P, _, hP, hov, _⟩ := exists_above k (AlgebraicClosure k) v
  obtain ⟨g, hg⟩ := exists_at_pull c P v
  have hm : (pullPrime c P).IsMaximal := by unfold pullPrime; infer_instance
  have hl : (pullPrime c P).LiesOver v.asIdeal := by unfold pullPrime; infer_instance
  obtain ⟨_, hd⟩ := h _ hm hl g hg
  obtain ⟨_, hd'⟩ := h' _ hm hl g hg
  exact Polynomial.funext (fun T => (hd T).trans (hd' T).symm)

end NumberFieldES.Frobenius

#print axioms NumberFieldES.Frobenius.gln_frobenius
#print axioms NumberFieldES.Frobenius.euler_unique
