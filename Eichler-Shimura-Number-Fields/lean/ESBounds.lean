import ESAnyDet
import ESTateGln
import ESGoodW
import ESChartB
import ESUniformization
import ESResults
import ESRestriction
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

/-- This computation only needs the centre degree, residue characteristic
and residue field size. -/
def Numerical (P : Pair k ℂ) (v : Place k) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal ∧
    ¬ p - 1 ∣ 2 * finrank ℚ P.E ∧ NoInversion (Ideal.absNorm v.asIdeal) (finrank ℚ P.E)

theorem Numerical.square_prime {p : ℕ} (he : finrank ℚ P.E = 1)
    (hp : p.Prime) (h5 : 5 ≤ p) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hq : Ideal.absNorm v.asIdeal = p ^ 2) : Numerical P v := by
  refine ⟨p, hp, hv, ?_, ?_⟩
  · rw [he]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2 * 1) h
    omega
  · rw [he, hq]
    exact noInversion_square_prime hp h5

/-- The splitting test is literal and uses no reciprocity-law hypothesis. -/
def NonsplitAway (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D]
    (v : Place k) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), (ℓ : 𝓞 k) ∉ v.asIdeal ∧
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra P.E L)
      (_ : Algebra ℚ_[ℓ] L) (_ : FiniteDimensional ℚ_[ℓ] L),
      ¬ Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)

theorem NonsplitAway.good (h : NonsplitAway P D v) (hp : ParallelTwo π)
    (hP : Belongs P π) (idx : P.Index 2) (M : Lie.RationalModel P D) :
    PotentiallyGoodAt P.A v := by
  obtain ⟨ℓ,hl,away,L,f,c,b,al,fd,hn⟩ := h
  exact TateAction.potentially_good_of_nonsplit L hp hP idx M away hn

theorem numerical_weil_on_family (hp : ParallelTwo π)
    (hP : Belongs P π) (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (hw : Trivial π) (num : Numerical P v) :
    CommWeil (ψ.fin v) ∧ ∀ σ : Irr (lf v) 2, (r _ 2 σ).Iso (ψ.fin v) → ¬ σ.SC := by
  obtain ⟨p,hp',hv,hnd,he⟩ := num
  obtain ⟨U,hr,hh⟩ := numerical_weil hp hw hP hp' hv hnd he
  have hc := link.comm_of_motivic ll hP U hr hh
  exact ⟨hc, fun σ hi => not_sc ll σ hi hc⟩

theorem numerical_at_bad (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (hw : Trivial π) (bad : ¬ GoodReductionAt P.A v) (good : PotentiallyGoodAt P.A v)
    (num : Numerical P v) : PrincipalAt P r ψ v ∧ orderAt I v = 2 := by
  obtain ⟨comm,sc⟩ := numerical_weil_on_family hp h.matched.1 ll link hw num
  have zero := (link.reduction v).2.mp good
  obtain ⟨p,hp',hv,hnd,_⟩ := num
  exact ⟨⟨good,zero,comm,sc,not_discrete zero comm⟩,
    (potential_bad hp hw h.matched.1 good (h.exactIdeal.2 v)
      ((h.exactIdeal.good_iff h.matched.1 v).not.mp bad)).2 p hp' hv hnd⟩

/-- Every calculation here precedes any choice of semistable model or
comparison on a good fibre. In particular the exclusion of supercuspidals
allows nonzero monodromy. -/
structure LocalBounds (π : CF k) (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k))
    (D : Type) [DivisionRing D] [Algebra P.E D] (r : Rec) (ψ : Fam k 2) : Prop where
  unramified : ∀ v : Place k, ¬ v.asIdeal ∣ I → PrincipalAt P r ψ v ∧ orderAt I v = 0
  numerical : Trivial π → ∀ v, Numerical P v →
    CommWeil (ψ.fin v) ∧ ∀ σ : Irr (lf v) 2, (r _ 2 σ).Iso (ψ.fin v) → ¬ σ.SC
  auxiliary : d = 2 → ∀ v, NonsplitAway P D v → PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0
  both : Trivial π → d = 2 → ∀ v : Place k, v.asIdeal ∣ I → NonsplitAway P D v →
    Numerical P v → PrincipalAt P r ψ v ∧ orderAt I v = 2

theorem bounds (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (M : Lie.RationalModel P D) : LocalBounds π P d I D r ψ := by
  have hs := h.exactIdeal.bad_iff_dvd h.matched.1
  have good (h2 : d = 2) (v) (hn : NonsplitAway P D v) : PotentiallyGoodAt P.A v := by
    subst d
    exact hn.good hp h.matched.1 h.matched.2.2.2.2.1 M
  refine ⟨?_, fun hw _ hn => numerical_weil_on_family hp h.matched.1 ll link hw hn,
    fun h2 v hn => ⟨good h2 v hn,(link.reduction v).2.mp (good h2 v hn)⟩,
    fun hw h2 v hd hn => numerical_at_bad hp h ll link hw ((hs v).mpr hd) (good h2 v hn)⟩
  intro v hv
  have hg : GoodReductionAt P.A v := Classical.byContradiction fun he => hv ((hs v).mp he)
  exact ⟨link.principal_of_good ll hg,(h.exactIdeal.good_iff h.matched.1 v).mp hg⟩

end NumberFieldES
#print axioms NumberFieldES.bounds
