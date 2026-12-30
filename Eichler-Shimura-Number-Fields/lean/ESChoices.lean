import ESTraceCheck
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

open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open Ramification (FixedFibre parameter_determinants)

/-- Alternatives addressing the case of nonzero monodromy. -/
def ReductionEvidence (π : CF k) (P : Pair k ℂ) (D : Type)
    [DivisionRing D] [Algebra P.E D] (v : Place k) : Prop :=
  NonsplitAway P D v ∨ Uniformization.SplitUniformization P v ∨
  (Trivial π ∧ Moderate π v) ∨
    ∃ (p : ℕ) (_ : Fact p.Prime), TateAction.RamifiedAt P D p ∧
      ((p : 𝓞 k) ∈ v.asIdeal → TateAction.PeriodsAt P v p)

/-- Alternatives addressing the inertia and Frobenius actions. -/
def ImageEvidence (π : CF k) (P : Pair k ℂ) [NumberField P.E] (D : Type)
    [DivisionRing D] [CharZero D] [Algebra P.E D] (v : Place k) : Prop :=
  Numerical P v ∨ ∃ U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2,
    IsRec (motivic π) v U ∧ (FixedFibre P.E D (ptV k v) U ∨
      ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal ∧
        ¬ p - 1 ∣ 2 * finrank ℚ P.E ∧
        ∃ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
          (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace ≠ 0)

def LocalEvidence (π : CF k) (P : Pair k ℂ) [NumberField P.E] (D : Type)
    [DivisionRing D] [CharZero D] [Algebra P.E D] (v : Place k) : Prop :=
  (Trivial π ∧ OneFibre P D v) ∨
    (ReductionEvidence π P D v ∧ (Trivial π → ImageEvidence π P D v))

theorem ReductionEvidence.good [NumberField P.E] (hh : ReductionEvidence π P D v)
    (hp : ParallelTwo π) (h : ArithmeticData π P 2 I) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ) :
    PotentiallyGoodAt P.A v := by
  obtain ⟨hb,_,_,_,idx,_,_,_,hd,_⟩ := h.matched
  rcases hh with hn | hu | ⟨hw,ht⟩ | ⟨p,_,ram,per⟩
  · exact hn.good hp hb idx M
  · exact hu.potentiallyGood M idx hd
  · exact ht.good hp h ll link hw
  · exact TateAction.good_of_periods hp hb idx M ram per

theorem ImageEvidence.conclusion [NumberField P.E] (hh : ImageEvidence π P D v)
    (hp : ParallelTwo π) (h : ArithmeticData π P 2 I) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ) (hw : Trivial π)
    (hd : v.asIdeal ∣ I) (hg : PotentiallyGoodAt P.A v) :
    PrincipalAt P r ψ v ∧ Even (orderAt I v) := by
  have hb := h.matched.1
  have bad := (h.exactIdeal.bad_iff_dvd hb v).mpr hd
  rcases hh with hn | ⟨U,hu,hf|⟨p,hp',hvp,hnd,F,hF,ht⟩⟩
  · obtain ⟨hpr,he⟩ := numerical_at_bad hp h ll link hw bad hg hn
    exact ⟨hpr,by rw [he]; exact ⟨1,rfl⟩⟩
  · exact of_fixed_fibre hp h ll link M hw U hu ((link.good_iff_motivic ll hb U hu).mp hg) hf
  · obtain ⟨F',hF',ht'⟩ := Ramification.arithmetic_trace_lift (ptV k v) U (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹
      (Ramification.deg_inverse_frob _ hF) ht
    have hc := tame_nonzero_trace hb hp.1 U hu (parameter_determinants hp hw hb hu).1
      hp' hvp hnd F' hF' ht'
    have he := (potential_bad hp hw hb hg (h.exactIdeal.2 v)
      ((h.exactIdeal.good_iff hb v).not.mp bad)).2 p hp' hvp hnd
    exact ⟨link.principal_of_motivic ll hb hg U hu hc,by rw [he]; exact ⟨1,rfl⟩⟩

/-- A separate choice is allowed at each bad prime. -/
theorem local_conclusion [NumberField P.E] (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D)
    (evidence : d = 2 → ∀ v : Place k, v.asIdeal ∣ I → LocalEvidence π P D v) :
    LocalData π P d I ∧ BadData π P d I := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  apply from_bad_places hp h ll link
  intro h2 v hv
  subst d
  rcases evidence rfl v hv with ⟨hw,hf⟩|⟨he,hi⟩
  · have ans := link.of_one_fibre ll M h.matched.2.2.2.2.1 hp hw h.matched.1 (h.exactIdeal.2 v) hf
    exact ⟨ans.1.1,fun _ => ans⟩
  · have hg := he.good hp h M ll link
    exact ⟨hg,fun hw => (hi hw).conclusion hp h M ll link hw hv hg⟩

end NumberFieldES
#print axioms NumberFieldES.local_conclusion