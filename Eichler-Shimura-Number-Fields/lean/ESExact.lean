import ESInputs02
import ESTaylorFinal
import ESBadConductor

/-!
# Exact coefficient field and the real-place case

Use the actual arithmetic conductor as the level for all spherical Hecke
operators. No geometric or cohomological comparison is required for this
step or for the case of a field with a real place.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Module Polynomial IsDedekindDomain UniqueFactorizationMonoid
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open scoped Classical
namespace NumberFieldES
open Conductor Taylor
variable {k : Fld} [NumberField k] {π : CF k} {P : Pair k ℂ} {d : ℕ} {I : Ideal (𝓞 k)}

theorem ArithmeticData.exact_level (h : ArithmeticData π P d I) (hp : ParallelTwo π) :
    Matches I (eigenvalues I π) π := by
  refine ⟨hp, fun _ => ⟨rfl,rfl⟩, fun v => ⟨orderAt I v, ⟨h.exactIdeal.2 v,?_⟩,?_⟩⟩
  · exact le_of_eq (HeightOneSpectrum.count_normalizedFactors_eq_multiplicity h.exactIdeal.1 v)
  · exact fun _ ha => exponent_unique ha.1 (h.exactIdeal.2 v)

/-- Both presentations of the coefficient field at the exact level and
    the norm identity for the associated Euler polynomials. -/
def SphericalData (π : CF k) (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) : Prop :=
  P.E = tField (eigenvalues I π) ∧ P.E = heckeField (eigenvalues I π) ∧
  ∃ Q : Place k → ℤ[X], IsEulerProduct P.A Q ∧
    ∀ v : Good I, (π.f.loc v.val).Sph ∧ TaylorFactor P π d (Q v.val) v.val ∧
      NormCount P d (eigenvalues I π) Q v

theorem ArithmeticData.spherical (h : ArithmeticData π P d I) (hp : ParallelTwo π) :
    SphericalData π P d I := by
  have ht := h.exact_level hp
  have dict : MainClauses.ArithmeticGeometry.Dict.OverField k := Results.words.2.2.2.2.2.2.2.2.1.2 k
  obtain ⟨he,_,Q,_,_,_,hq,good⟩ := ht.arithmetic_data dict
    Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 h.exactIdeal.1 h.matched
  have e := ht.fields h.exactIdeal.1 h.matched.2.2.2.1 (Q := Q) (d := d) (P := P)
    (fun v => (good v).2.2)
  exact ⟨e.1,he,Q,hq,good⟩

/-- The unrestricted arithmetic conclusion for arbitrary number fields. -/
theorem exact_arithmetic (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)), ArithmeticData π P d I ∧
      SphericalData π P d I ∧ ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D)
        (_ : Algebra P.E D) (M : Lie.RationalModel P D),
        AlgebraData P d D M ∧ PowerData P D d := by
  obtain ⟨P,d,I,h,D,dr,hz,alg,M,ha⟩ := arithmetic π hp
  exact ⟨P,d,I,h,h.spherical hp,D,dr,hz,alg,M,ha,powers h.matched M⟩

/-- The division algebra is the coefficient field. The real embedding
    need not be the only infinite place, and K need not be totally real. -/
theorem real_place (π : CF k) (hp : ParallelTwo π)
    (τ : k →+* ℂ) (hτ : ComplexEmbedding.IsReal τ) :
    ∃ (P : Pair k ℂ) (I : Ideal (𝓞 k)), ArithmeticData π P 1 I ∧
      SphericalData π P 1 I ∧ LocalData π P 1 I ∧
      ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D)
        (_ : Algebra P.E D) (M : Lie.RationalModel P D),
        AlgebraData P 1 D M ∧ PowerData P D 1 ∧ Nonempty (P.E ≃ₐ[P.E] D) := by
  obtain ⟨P,d,I,h,hs,D,dr,hz,alg,M,ha,hpwr⟩ := exact_arithmetic π hp
  obtain ⟨hd,he⟩ := hpwr.real τ hτ
  subst d
  let _ : NumberField P.E := h.matched.2.2.1
  have hn : ¬ P.Index 2 := by
    intro hi
    have e := ha.2.1.symm.trans (M.relative_rank hi)
    norm_num at e
  refine ⟨P,I,h,hs,finite_places hp h M ?_,D,dr,hz,alg,M,ha,hpwr,he⟩
  exact ⟨fun i => (hn i).elim, fun i => (hn i).elim⟩

end NumberFieldES
#print axioms NumberFieldES.ArithmeticData.exact_level
#print axioms NumberFieldES.ArithmeticData.spherical
#print axioms NumberFieldES.exact_arithmetic
#print axioms NumberFieldES.real_place