import ESBounds
import ESOne
import ESTateMonoA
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

/-- Only the primes dividing the exact automorphic conductor occur. -/
def Needs (π : CF k) (P : Pair k ℂ) [NumberField P.E]
    (D : Type) [DivisionRing D] [CharZero D] [Algebra P.E D] (v : Place k) : Prop :=
  (Trivial π ∧ OneFibre P D v) ∨ ((NonsplitAway P D v ∨ Uniformization.SplitUniformization P v) ∧
    (Trivial π → Numerical P v))

omit [CharZero D] in
theorem NonsplitAway.of_two (h : TateAction.TwoCharacteristics P D) (v : Place k) :
    NonsplitAway P D v := by
  obtain ⟨p,q,hp,hq,hne,A,B⟩ := h
  rcases TateAction.away_or_away (v := v) hne with h | h
  · exact ⟨p,hp,h,A⟩
  · exact ⟨q,hq,h,B⟩

/-- Assemble just the local conclusions on the finite support. -/
theorem from_bad_places (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (bad : d = 2 → ∀ v : Place k, v.asIdeal ∣ I → PotentiallyGoodAt P.A v ∧
      (Trivial π → PrincipalAt P r ψ v ∧ Even (orderAt I v))) :
    LocalData π P d I ∧ BadData π P d I := by
  have hs := h.exactIdeal.bad_iff_dvd h.matched.1
  have all (h2 : d = 2) (v : Place k) : PotentiallyGoodAt P.A v ∧
      (Trivial π → PrincipalAt P r ψ v ∧ Even (orderAt I v)) := by
    by_cases hv : v.asIdeal ∣ I
    · exact bad h2 v hv
    have hg : GoodReductionAt P.A v := Classical.byContradiction fun he => hv ((hs v).mp he)
    have hpr := link.principal_of_good ll hg
    exact ⟨hpr.1, fun _ => ⟨hpr, by rw [(h.exactIdeal.good_iff h.matched.1 v).mp hg]; exact ⟨0,rfl⟩⟩⟩
  have good (h2 : d = 2) (v : Place k) : PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0 :=
    ⟨(all h2 v).1, (link.reduction v).2.mp (all h2 v).1⟩
  obtain ⟨_,_,_,_,_,_,cases,_⟩ := h.matched
  have sq (hw : Trivial π) (h2 : d = 2) : IsSquare I :=
    (square_iff_even h.exactIdeal.1).mpr fun v => ((all h2 v).2 hw).2
  suffices hl : LocalData π P d I from ⟨hl,h.bad hp hl⟩
  refine ⟨a,ε,r,ll,ψ,link,good,?_,fun hw h2 v => (all h2 v).2 hw,?_,sq,?_⟩
  · rintro ⟨v,hv⟩
    exact cases.resolve_right fun h2 => hv (good h2 v).2
  · rintro hw ⟨v,t,ht⟩
    exact cases.resolve_right fun h2 => ((all h2 v).2 hw).1.2.2.2.2 t ht
  · exact fun hw hn => cases.resolve_right fun h2 => hn (sq hw h2)

theorem from_witnesses [NumberField P.E] (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ) (M : Lie.RationalModel P D)
    (hh : d = 2 → ∀ v : Place k, v.asIdeal ∣ I → Needs π P D v) :
    LocalData π P d I ∧ BadData π P d I := by
  apply from_bad_places hp h ll link
  intro h2 v hv
  subst d
  obtain ⟨hb,_,_,_,idx,_,_,_,hd,_⟩ := h.matched
  rcases hh rfl v hv with ⟨hw,hf⟩ | ⟨hg,hnum⟩
  · have hx := link.of_one_fibre ll M idx hp hw hb (h.exactIdeal.2 v) hf
    exact ⟨hx.1.1,fun _ => hx⟩
  · have g : PotentiallyGoodAt P.A v := hg.elim (fun e => e.good hp hb idx M)
      (fun u => u.potentiallyGood M idx hd)
    refine ⟨g,fun hw => ?_⟩
    have bad := (h.exactIdeal.bad_iff_dvd hb v).mpr hv
    obtain ⟨pr,e⟩ := numerical_at_bad hp h ll link hw bad g (hnum hw)
    exact ⟨pr,by rw [e]; exact ⟨1,rfl⟩⟩

theorem unit_conductor (hp : ParallelTwo π) (h1 : ExactIdeal π 1) :
    ∃ P d, ExactResult π P d 1 ∧ LocalData π P d 1 ∧ BadData π P d 1 := by
  obtain ⟨P,d,I,h,D,dr,hz,alg,M,ha⟩ := arithmetic π hp
  have hi := h.uniqueIdeal 1 h1
  subst I
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  refine ⟨P,d,h.result hp ha,from_bad_places hp h ll link ?_⟩
  intro _ v hv
  exact (v.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.mpr
    ((Ideal.dvd_iff_le.mp hv) (by simp)))).elim

/-- The unconditional output fixes the pair, index, conductor, rational
algebra and family before stating the remaining implications. -/
theorem strengthened (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) (_ : NumberField P.E)
      (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D)
      (M : Lie.RationalModel P D) (a : ArtinMapFamily) (ε : EpsilonFactorFunction)
      (r : Rec) (ψ : Fam k 2),
      ExactResult π P d I ∧ AlgebraData P d D M ∧ IsLocalLanglandsData a ε r ∧
      Linked ε r P π ψ ∧ LocalBounds π P d I D r ψ ∧
      {v : Place k | v.asIdeal ∣ I}.Finite ∧
      ((d = 2 → ∀ v : Place k, v.asIdeal ∣ I → Needs π P D v) →
        LocalData π P d I ∧ BadData π P d I) ∧
      ((d = 2 → TateAction.TwoCharacteristics P D) →
        (Trivial π → d = 2 → ∀ v : Place k, v.asIdeal ∣ I → Numerical P v) →
        LocalData π P d I ∧ BadData π P d I) := by
  obtain ⟨P,d,I,h,D,dr,hz,alg,M,ha⟩ := arithmetic π hp
  let _ : NumberField P.E := h.matched.2.2.1
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  refine ⟨P,d,I,_,D,_,_,_,M,a,ε,r,ψ,h.result hp ha,ha,ll,link,bounds hp h ll link M,
    Ideal.finite_factors h.exactIdeal.1,from_witnesses hp h ll link M,?_⟩
  intro hn ht
  apply from_witnesses hp h ll link M
  exact fun h2 v hv => Or.inr ⟨.inl (.of_two (hn h2) v), fun hw => ht hw h2 v hv⟩

end NumberFieldES
#print axioms NumberFieldES.strengthened
#print axioms NumberFieldES.from_witnesses
#print axioms NumberFieldES.unit_conductor