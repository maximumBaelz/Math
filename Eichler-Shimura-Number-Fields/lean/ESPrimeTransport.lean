import Mathlib

/-! Conjugating inertia above a fixed prime of a number field. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField
open scoped Pointwise

namespace NumberFieldES.Potential

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Transitivity on primes for a possibly infinite Galois extension. -/
theorem primes_conjugate (p q : Ideal (𝓞 L)) [p.IsPrime] [q.IsPrime]
    (h : p.under (𝓞 K) = q.under (𝓞 K)) :
    ∃ b : Gal(L/K), q = b • p := by
  let _ : TopologicalSpace (𝓞 L) := ⊥
  have : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  have : ContinuousSMul Gal(L/K) (𝓞 L) := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro x
    have he : MulAction.stabilizer Gal(L/K) x = MulAction.stabilizer Gal(L/K) x.val := by
      ext g
      exact ⟨fun e => congrArg (fun z : 𝓞 L => z.val) e,
        fun e => RingOfIntegers.ext e⟩
    rw [he]
    exact stabilizer_isOpen_of_isIntegral (K := K) x.val
  have : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) := by
    constructor
    intro g z a
    apply RingOfIntegers.ext
    change g (algebraMap K L z.val * a.val) = algebraMap K L z.val * g a.val
    rw [map_mul, g.commutes]
  have : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
    constructor
    intro x hx
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
      (k := K) x.val).mpr (fun g => congrArg (fun z : 𝓞 L => z.val) (hx g))
    have hi : IsIntegral ℤ y := by
      apply (isIntegral_algebraMap_iff (B := L)).mp
      rw [hy]
      exact x.property
    exact ⟨⟨y, hi⟩, RingOfIntegers.ext hy⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Gal(L/K)) p q h

/-- Finite order on one inertia group propagates to every conjugate. -/
theorem inertia_transport {H : Type*} [Group H] (R : Gal(L/K) →* H)
    {p q : Ideal (𝓞 L)} [p.IsPrime] [q.IsPrime]
    (h : p.under (𝓞 K) = q.under (𝓞 K))
    (hp : ∀ g ∈ p.inertia Gal(L/K), ∃ n : ℕ, 0 < n ∧ (R g) ^ n = 1) :
    ∀ g ∈ q.inertia Gal(L/K), ∃ n : ℕ, 0 < n ∧ (R g) ^ n = 1 := by
  obtain ⟨b, hb⟩ := primes_conjugate p q h
  rw [hb, Ideal.inertia_smul]
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨n, hn, he⟩ := hp g hg
  refine ⟨n, hn, ?_⟩
  rw [← map_pow, ← map_pow]
  change R (b * g ^ n * b⁻¹) = 1
  rw [map_mul, map_mul, map_inv, map_pow, he, mul_one, mul_inv_cancel]

end NumberFieldES.Potential

#print axioms NumberFieldES.Potential.inertia_transport