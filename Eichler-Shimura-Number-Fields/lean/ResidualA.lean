import ESPotentialGlobal
import ESNoHamiltonTrivial
import ESGlobalCyclic
import ESAdjointD
import ESHasseFinite
import ESDefinite
import ESFiniteStructure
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




open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)

/-- A nonzero trace test at residue characteristic prime to all
possible inertia orders. It does not need an archimedean bound. -/
def TraceWitness (π : CF k) (P : Pair k ℂ) (v : Place k) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal ∧ ¬ p - 1 ∣ 2 * finrank ℚ P.E ∧
    ∃ U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2, IsRec (motivic π) v U ∧
      ∃ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
        (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace ≠ 0

/-- The residual places are specified without referring to a
hypothetical special fibre or to the conclusion of the local theorem. -/
def ResidualPlace (π : CF k) (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D]
    (I : Ideal (𝓞 k)) (v : Place k) : Prop :=
  v.asIdeal ∣ I ∧
  (∀ (p : ℕ) [Fact p.Prime], RamifiedAt P D p → (p : 𝓞 k) ∈ v.asIdeal) ∧
  IntegralFrobenius π v ∧ ¬ Numerical P v ∧ ¬ TraceWitness π P v

theorem ramification_of_trivial (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M) (hw : Trivial π) :
    FiniteRamification P D := by
  let _ : NumberField P.E := h.matched.2.2.1
  exact (ramified_or_hamilton law M ha).resolve_right
    (Definite.no_hamilton_of_parallel st M hp hw h.matched.1 h.matched.2.2.2.2.1)

/-- For a single system, every obstruction to the local conclusion
has the same residue characteristic. -/
theorem principal_or_residual (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π) (ram : FiniteRamification P D)
    (v : Place k) : (PrincipalAt P r ψ v ∧ Even (orderAt I v)) ∨ ResidualPlace π P D I v := by
  let _ : NumberField P.E := h.matched.2.2.1
  by_cases hv : v.asIdeal ∣ I
  swap
  · have hg : GoodReductionAt P.A v :=
      Classical.byContradiction fun he => hv ((h.exactIdeal.bad_iff_dvd h.matched.1 v).mp he)
    exact Or.inl ⟨link.principal_of_good ll hg,
      by rw [(h.exactIdeal.good_iff h.matched.1 v).mp hg]; exact ⟨0,rfl⟩⟩
  obtain ⟨p,fp,ram⟩ := ram
  have hg := potential_everywhere hp h.matched.1 h.matched.2.2.2.2.1 M ram v
  by_cases ha : NonsplitAway P D v
  · exact Or.inl (by_nonsplit_away hp h M ll link hw ha)
  have hs (ℓ : ℕ) [hl : Fact ℓ.Prime] (ram' : RamifiedAt P D ℓ) :
      (ℓ : 𝓞 k) ∈ v.asIdeal :=
    Classical.byContradiction fun hne => ha ⟨ℓ,hl,hne,ram'⟩
  by_cases hn : Numerical P v
  · exact Or.inl ((show ImageEvidence π P D v from .inl hn).conclusion hp h M ll link hw hv hg)
  by_cases ht : TraceWitness π P v
  · obtain ⟨l,hl,hv',hnd,U,hu,F,hF,hne⟩ := ht
    have i : ImageEvidence π P D v := .inr ⟨U,hu,.inr ⟨l,hl,hv',hnd,F,hF,hne⟩⟩
    exact Or.inl (i.conclusion hp h M ll link hw hv hg)
  by_cases hi : IntegralFrobenius π v
  · exact Or.inr ⟨hv,hs,hi,hn,ht⟩
  unfold IntegralFrobenius at hi
  push Not at hi
  obtain ⟨U,hU,F,hF,ht⟩ := hi
  exact Or.inl (by_adjoint_trace hp h M ll link hw ram U hU F hF ht)

theorem single_characteristic (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π) (ram : FiniteRamification P D) :
    ∃ p : ℕ, p.Prime ∧ ∀ v : Place k,
      (PrincipalAt P r ψ v ∧ Even (orderAt I v)) ∨ ((p : 𝓞 k) ∈ v.asIdeal ∧
        ResidualPlace π P D I v) := by
  obtain ⟨p,fp,ns⟩ := ram
  refine ⟨p,fp.out,fun v => ?_⟩
  exact (principal_or_residual hp h M ll link hw ⟨p,fp,ns⟩ v).imp_right fun e => ⟨e.2.1 p ns,e⟩
end NumberFieldES
#print axioms NumberFieldES.ramification_of_trivial
#print axioms NumberFieldES.principal_or_residual
#print axioms NumberFieldES.single_characteristic
