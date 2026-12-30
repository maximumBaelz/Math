import ResidualA
set_option autoImplicit false
set_option maxHeartbeats 1350000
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





/-- Only the remaining primes in the quaternionic case need
a comparison with a common special fibre. -/
def ComparisonAtResidual (π : CF k) (P : Pair k ℂ) [NumberField P.E] (d : ℕ)
    (D : Type) [DivisionRing D] [CharZero D] [Algebra P.E D] (I : Ideal (𝓞 k)) : Prop :=
    Trivial π → d = 2 → ∀ v, ResidualPlace π P D I v → OneFibre P D v

def Consequences (π : CF k) (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) : Prop :=
    LocalData π P d I ∧ BadData π P d I ∧
    (Trivial π → d = 2 → CyclicConclusion P.A) ∧
    (Trivial π → d = 2 → finrank ℚ P.E = 1 → RationalCyclicConclusion P.A)

theorem residual_comparison [NumberField P.E]
    (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P d D M)
    (test : ComparisonAtResidual π P d D I) : Consequences π P d I := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  suffices hl : LocalData π P d I ∧ BadData π P d I from
    ⟨hl.1,hl.2,cyclic_from_local hp h hl.1,rational_from_local hp h hl.1⟩
  apply from_bad_places hp h ll link
  rintro rfl v _
  refine ⟨potential_from_gln_clauses law st hp h M ha v,fun hw => ?_⟩
  have ram := ramification_of_trivial law st hp h M ha hw
  rcases principal_or_residual hp h M ll link hw ram v with yes | rem
  · exact yes
  exact link.of_one_fibre ll M h.matched.2.2.2.2.1 hp hw h.matched.1
    (h.exactIdeal.2 v) (test hw rfl v rem)

/-- Potential good reduction already suffices for the bad Euler factors
and the conductor formula at primes outside the totient obstruction. -/
theorem bad_without_comparison (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P d D M) : BadData π P d I := by
  rintro hw rfl v hv
  exact potential_bad hp hw h.matched.1 (potential_from_gln_clauses law st hp h M ha v)
    (h.exactIdeal.2 v) ((h.exactIdeal.good_iff h.matched.1 v).not.mp hv)

/-- Every odd conductor exponent in the quaternionic case is over
a single small rational prime. No common fibre is assumed. -/
theorem odd_exponents (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M) (hw : Trivial π) :
    ∃ p : ℕ, p.Prime ∧ ∀ v : Place k, ¬ Even (orderAt I v) →
      (p : 𝓞 k) ∈ v.asIdeal ∧ p - 1 ∣ 2 * finrank ℚ P.E ∧ ResidualPlace π P D I v := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  have ram := ramification_of_trivial law st hp h M ha hw
  obtain ⟨p,pp,hp'⟩ := single_characteristic hp h M ll link hw ram
  refine ⟨p,pp,fun v hv => ?_⟩
  obtain ⟨hv',rem⟩ := (hp' v).resolve_left fun H => hv H.2
  refine ⟨hv',?_,rem⟩
  by_contra hn
  have bad := (h.exactIdeal.bad_iff_dvd h.matched.1 v).mpr rem.1
  have e := (bad_without_comparison law st hp h M ha hw rfl v bad).2 p pp hv' hn
  exact hv (by rw [e]; exact ⟨1,rfl⟩)

/-- Two odd exponents above different rational primes force index one. -/
theorem index_one_of_two_odd (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P d D M) (hw : Trivial π)
    (u v : Place k) (hu : ¬ Even (orderAt I u)) (hv : ¬ Even (orderAt I v))
    (diff : ∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ u.asIdeal → (p : 𝓞 k) ∉ v.asIdeal) : d = 1 := by
  obtain ⟨_,_,_,_,_,_,cases,_⟩ := h.matched
  apply cases.resolve_right
  rintro rfl
  obtain ⟨p,pp,ho⟩ := odd_exponents law st hp h M ha hw
  exact diff p pp (ho u hu).1 (ho v hv).1

theorem no_residual_of_two [NumberField P.E]
    (two : d = 2 → TwoCharacteristics P D) : ComparisonAtResidual π P d D I := by
  intro _ h2 v hv
  obtain ⟨ℓ,fp,away,ns⟩ := NonsplitAway.of_two (two h2) v
  exact (away (hv.2.1 ℓ ns)).elim
end NumberFieldES
#print axioms NumberFieldES.residual_comparison
#print axioms NumberFieldES.bad_without_comparison
#print axioms NumberFieldES.odd_exponents
#print axioms NumberFieldES.index_one_of_two_odd
