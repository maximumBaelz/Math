import ESChoices
import ESDegree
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


/-- A condition on the actual local parameter, independent of the choice
of the division algebra and of its geometric realizations. -/
def TraceTest (π : CF k) (P : Pair k ℂ) (v : Place k) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal ∧ ¬ p - 1 ∣ 2 * finrank ℚ P.E ∧
    ∃ (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2),
    IsRec (motivic π) v U ∧ ∃ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
      (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace ≠ 0 ∧
      ‖(U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace‖ ≤
        2 * Real.sqrt (Ideal.absNorm v.asIdeal)

theorem from_traces (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (hw : Trivial π) (cover : d = 2 → ∀ v : Place k, v.asIdeal ∣ I → TraceTest π P v) :
    LocalData π P d I ∧ BadData π P d I ∧
    (d = 2 → ∀ v : Place k, v.asIdeal ∣ I → orderAt I v = 2) := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  have aux (hd : d = 2) (v : Place k) (hv : v.asIdeal ∣ I) :
      PotentiallyGoodAt P.A v ∧ PrincipalAt P r ψ v ∧ orderAt I v = 2 := by
    subst d
    have hb := h.matched.1
    have bad := (h.exactIdeal.bad_iff_dvd hb v).mpr hv
    obtain ⟨p,hp',hvp,hnd,U,hu,F,hF,ht,hn⟩ := cover rfl v hv
    have hg := (by_trace hp h ll link hw hu hF
      (not_extreme (NumberField.HeightOneSpectrum.one_lt_absNorm v) _ hn)).1
    obtain ⟨F',hF',ht'⟩ := Ramification.arithmetic_trace_lift (ptV k v) U (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹
      (Ramification.deg_inverse_frob _ hF) ht
    have hc := tame_nonzero_trace hb hp.1 U hu (parameter_determinants hp hw hb hu).1
      hp' hvp hnd F' hF' ht'
    have he := (potential_bad hp hw hb hg (h.exactIdeal.2 v)
      ((h.exactIdeal.good_iff hb v).not.mp bad)).2 p hp' hvp hnd
    exact ⟨hg,link.principal_of_motivic ll hb hg U hu hc,he⟩
  have H := from_bad_places hp h ll link (by
    intro hd v hv
    obtain ⟨hg,hpr,he⟩ := aux hd v hv
    exact ⟨hg, fun _ => ⟨hpr,by rw [he]; exact ⟨1,rfl⟩⟩⟩)
  exact ⟨H.1,H.2, fun hd v hv => (aux hd v hv).2.2⟩

/-- Single set of witnesses. The final two implications concern refinements
of the output and are not needed to obtain the exact arithmetic statement. -/
theorem companion (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) (_ : NumberField P.E)
      (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D)
      (M : Lie.RationalModel P D) (a : ArtinMapFamily) (ε : EpsilonFactorFunction)
      (r : Rec) (ψ : Fam k 2),
      ExactResult π P d I ∧ AlgebraData P d D M ∧ IsLocalLanglandsData a ε r ∧
      Linked ε r P π ψ ∧ LocalBounds π P d I D r ψ ∧
      {v : Place k | v.asIdeal ∣ I}.Finite ∧
      (∀ (L : Type) [Field L] [Algebra P.E L] [FiniteDimensional P.E L],
        (k →+* L) → d ∣ finrank P.E L) ∧
      ((d = 2 → ∀ v : Place k, v.asIdeal ∣ I → LocalEvidence π P D v) →
        LocalData π P d I ∧ BadData π P d I) ∧
      (Trivial π → (d = 2 → ∀ v : Place k, v.asIdeal ∣ I → TraceTest π P v) →
        LocalData π P d I ∧ BadData π P d I ∧
        (d = 2 → ∀ v : Place k, v.asIdeal ∣ I → orderAt I v = 2)) := by
  obtain ⟨P,d,I,nf,D,dr,hz,alg,M,a,ε,r,ψ,h,ha,ll,link,hb,supp,_⟩ := strengthened π hp
  exact ⟨P,d,I,nf,D,dr,hz,alg,M,a,ε,r,ψ,h,ha,ll,link,hb,supp,
    fun L _ _ _ j => degree_test h L j, local_conclusion hp h.arithmetic M,
    from_traces hp h.arithmetic⟩

end NumberFieldES
#print axioms NumberFieldES.from_traces
#print axioms NumberFieldES.companion