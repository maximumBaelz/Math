import ESNumberFields
import ESHasseFinite
import ESDefinite
import ESFiniteStructure
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical
open scoped TensorProduct
open Module
namespace NumberFieldES
open Upstream Conductor
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

variable {d : ℕ} {I : Ideal (𝓞 k)} {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]


open TateAction


/-- A rational quaternion division algebra over the centre either admits a
Hamilton embedding or has a nonsplit place over a rational prime. -/
theorem ramified_or_hamilton [NumberField P.E]
    (law : Hasse.CyclicNormLaw)
    (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M) :
    FiniteRamification P D ∨ ∃ q : D →+* Quaternion ℝ, Function.Injective q := by
  by_cases h : ∃ q : D →+* Quaternion ℝ, Function.Injective q
  · exact Or.inr h
  have hc : Algebra.IsCentral P.E D := ha.1
  obtain ⟨w,hw⟩ := Hasse.finite_ramification (E := P.E) (D := D) law ha.2.1 h
  obtain ⟨p,fp,al,fd⟩ := Hasse.over_padic w
  have hwc : CharZero (w.adicCompletion P.E) := by
    constructor
    intro m n he
    apply Nat.cast_injective (R := P.E)
    apply (algebraMap P.E (w.adicCompletion P.E)).injective
    rwa [map_natCast,map_natCast]
  exact Or.inl ⟨p,fp,w.adicCompletion P.E,inferInstance,inferInstance,inferInstance,al,fd,hw⟩

/-- Potential good reduction using the cyclic norm theorem and
polarizations in splitting coordinates, with no semistable reduction
or nonsplit finite place assumed. Only an auxiliary prime away from v
is needed for the polarization. -/
theorem potential_from_polarizations [NumberField P.E]
    (law : Hasse.CyclicNormLaw) (hp : ParallelTwo π)
    (h : ArithmeticData π P 2 I) (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M)
    {ℓ : ℕ} [Fact ℓ.Prime] (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    {lam : P.E →+* PadicAlgCl ℓ} (pol : Definite.PolarizedAt P D lam) :
    PotentiallyGoodAt P.A v := by
  have hd : FiniteDimensional P.E D := FiniteDimensional.of_finrank_pos
    (show 0 < Module.finrank P.E D by rw [ha.2.1]; decide)
  have hfd : FiniteDimensional ℚ D := Module.Finite.trans P.E D
  have hb := h.matched.1
  have hi := h.matched.2.2.2.2.1
  rcases ramified_or_hamilton law M ha with ⟨p,fp,ram⟩ | ⟨q,_⟩
  · exact potential_everywhere hp hb hi M ram v
  · exact Definite.potential_of_hamilton hp hb hi away pol q

theorem local_from_polarizations [NumberField P.E]
    (law : Hasse.CyclicNormLaw) (hp : ParallelTwo π)
    (h : ArithmeticData π P d I) (M : Lie.RationalModel P D) (ha : AlgebraData P d D M)
    (pol : d = 2 → ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ lam : P.E →+* PadicAlgCl ℓ,
      Definite.PolarizedAt P D lam)
    (test : Trivial π → d = 2 → ∀ v : Place k, v.asIdeal ∣ I → ImageEvidence π P D v) :
    LocalData π P d I ∧ BadData π P d I := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  apply from_bad_places hp h ll link
  intro h2 v hv
  subst d
  obtain ⟨ℓ,hℓ,away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨lam,hpol⟩ := pol rfl ℓ
  have hg := potential_from_polarizations law hp h M ha away hpol
  exact ⟨hg,fun hw => (test hw rfl v hv).conclusion hp h M ll link hw hv hg⟩
end NumberFieldES

#print axioms NumberFieldES.ramified_or_hamilton
#print axioms NumberFieldES.potential_from_polarizations
#print axioms NumberFieldES.local_from_polarizations
