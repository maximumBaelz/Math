import ESCyclicBridge
import ESArithmeticFrobenius
import ESClosure
import ArbitraryES

/-!
# The bad Euler polynomial of a quaternionic constituent

The local block is covariant. In the gln definitions the inverse Euler factor
is computed on dual invariants. The map identifying the two inertia actions
can include a change of basis and a coefficient embedding.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace NumberFieldES.GoodReduction.GeometricPlace

open NumberField Matrix Polynomial
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.AbelianCuspForms (Rep Pair Constituent)
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open NumberFieldES.Frobenius

variable {k : Fld} [NumberField k] {E : Type} [Field E] [NumberField E]
    {A : InertiaData.{0,0} k} {v : Place k} (B : GeometricPlace E A v)
    {ℓ : ℕ} [Fact ℓ.Prime]

/-- Identification of the covariant constituent on inertia at a chosen
prime of the algebraic closure. The surjection is onto the inertia image. -/
def MatchesAt (c : Qb ≃ₐ[k] AlgebraicClosure k) (t : Rep k ℓ 2) (𝔓 : Ideal (𝓞 Qb)) : Prop :=
  ∃ (ι : B.Ω →+* PadicAlgCl ℓ) (q : 𝔓.inertia Gal(Qb/k) →* A.image v)
    (C : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)),
    Function.Surjective q ∧ IsUnit C ∧ ∀ g : 𝔓.inertia Gal(Qb/k),
      (t (c.autCongr g.val)).val * C = C * (B.fibre.r (B.fibre.X (q g))).map ι

/-- The invariant subspace in the actual gln Euler-factor definition is zero. -/
theorem fixed_vectors_subsingleton (hv : v ∈ A.bad)
    {c : Qb ≃ₐ[k] AlgebraicClosure k} {t : Rep k ℓ 2} {𝔓 : Ideal (𝓞 Qb)}
    (hm : B.MatchesAt c t 𝔓) :
    Subsingleton (FontaineMazurTheory.fixedVectors (cohomology c t.toMonoidHom)
      (𝔓.inertia Gal(Qb/k))) := by
  obtain ⟨ι, q, C, hq, hC, hτ⟩ := hm
  refine B.dual_fixed_space hv ι q hq (fun g => (t (c.autCongr g.val)).val) C hC hτ _ ?_
  intro z hz g
  change (t (c.autCongr ((g⁻¹).val))).valᵀ *ᵥ z = z
  rw [Subgroup.coe_inv, map_inv, map_inv]
  exact hz g.val g.property

/-- At a bad place an inverse Euler polynomial satisfying gln's determinant
definition equals one. A single compatible Frobenius lift suffices. -/
theorem bad_euler_at (hv : v ∈ A.bad)
    {c : Qb ≃ₐ[k] AlgebraicClosure k} {t : Rep k ℓ 2}
    {𝔓 : Ideal (𝓞 Qb)} (hmax : 𝔓.IsMaximal) (hover : 𝔓.LiesOver v.asIdeal)
    (g : Gal(Qb/k)) (hf : ∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓)
    (hm : B.MatchesAt c t 𝔓) {Q : (PadicAlgCl ℓ)[X]}
    (hQ : HasEulerFactor (cohomology c t.toMonoidHom) v Q) : Q = 1 := by
  obtain ⟨keeps, heval⟩ := hQ 𝔓 hmax hover g hf
  let _ := B.fixed_vectors_subsingleton hv hm
  exact inverse_factor_one _ Q heval

/-- Identify the covariant constituent with this geometric block at just
the chosen prime of the algebraic closure of k. -/
def IsBlock (t : Rep k ℓ 2) : Prop :=
  ∃ (ι : B.Ω →+* PadicAlgCl ℓ) (C : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)),
    IsUnit C ∧ ∀ g : Inertia (A.prime v),
      (t g.val).val * C = C * (B.fibre.r (B.fibre.X (A.action v g))).map ι

/-- Changing the algebraic closure transports both the chosen prime and
its full inertia image. -/
theorem matches_pull (c : Qb ≃ₐ[k] AlgebraicClosure k) {t : Rep k ℓ 2} (hb : B.IsBlock t) :
    B.MatchesAt c t (pullPrime c (A.prime v).val) := by
  obtain ⟨ι, C, hC, hτ⟩ := hb
  let e := inertiaEquiv c (A.prime v).val
  exact ⟨ι, (A.action v).comp e.toMonoidHom, C, (A.onto v).comp e.surjective,
    hC, fun g => hτ (e g)⟩

/-- The inverse Euler polynomial over the centre is one at a bad place.
The Frobenius lift at this particular prime is obtained by compactness.
No separate existence or compatibility assumption at other primes is needed. -/
theorem bad_inverse_one (hv : v ∈ A.bad)
    {P : Pair k ℂ} (lam : P.E →+* PadicAlgCl ℓ)
    {d : ℕ} (t : Rep k ℓ 2) (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (hℓ : (ℓ : 𝓞 k) ∉ v.asIdeal) (hb : B.IsBlock t) {Q : P.E[X]}
    (hQ : Realizes P v Q) : Q = 1 := by
  obtain ⟨c⟩ := closure_choice ℚ k
  have hP := (A.prime v).property.1
  have hov := (A.prime v).property.2
  let 𝔓 := pullPrime c (A.prime v).val
  have hmax : 𝔓.IsMaximal := by
    unfold 𝔓 pullPrime
    infer_instance
  have hover : 𝔓.LiesOver v.asIdeal := by
    unfold 𝔓 pullPrime
    infer_instance
  obtain ⟨g, hf⟩ := exists_at_pull c (A.prime v).val v
  apply Polynomial.map_injective lam lam.injective
  rw [Polynomial.map_one]
  exact B.bad_euler_at hv hmax hover g hf (B.matches_pull c hb) (hQ ℓ lam c 2 d t ht hℓ)

end NumberFieldES.GoodReduction.GeometricPlace

#print axioms NumberFieldES.GoodReduction.GeometricPlace.fixed_vectors_subsingleton
#print axioms NumberFieldES.GoodReduction.GeometricPlace.bad_euler_at
#print axioms NumberFieldES.GoodReduction.GeometricPlace.matches_pull
#print axioms NumberFieldES.GoodReduction.GeometricPlace.bad_inverse_one
