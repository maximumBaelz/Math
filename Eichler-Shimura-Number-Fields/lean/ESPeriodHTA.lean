import ESPeriodDetA
import ESPeriodFilC

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open scoped Classical

namespace NumberFieldES.TateAction
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry (dual)
open LocalCorrespondence.LF (deg)
open NumberFieldES.Upstream (Linked inertia_power)
open scoped TensorProduct

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}


open PadicHodge
open MainClauses.ArithmeticGeometry.Ring (IsSplitting IsFontaineWeilDeligneWith
  FontaineDst semistableToDeRham semistableFrobenius mono DeRhamFiltrationTensor)


open MainClauses.ArithmeticGeometry (IsSemisimple IsIrreducible)
open MainClauses.ArithmeticGeometry.Ring (IsRep IsFontaineWeilDeligne)

open MainClauses.ArithmeticGeometry.Ring (HasDegree)

def HodgeDetAt (P : Pair k ℂ) (v : Place k) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (lam : P.E →+* Qp p) (t : Rep k p 2),
  Constituent P.A (fun e => lam (P.toImageField e)) 2 t →
  ∀ R, IsRestriction (dual t.toMonoidHom) v R →
  ∀ e K ρ, IsLocalGaloisReading R e K ρ → IsRep K ρ →
  ∀ S N, IsFontaineWeilDeligne K ρ S N → N ≠ 0 →
   (∀ g ∈ K.fixingSubgroup, ∀ f : ℕ, 0 < f → HasDegree g f 0 →
     ∃ m : ℕ, 0 < m ∧ ((p : Qp p)^f * (S g).det)^m = 1) ∧
   (∀ L, IsSplitting K ρ L → ∀ τ : Γ p, HasHT L.fixingSubgroup ρ τ {0,1})


open MainClauses.ArithmeticGeometry.Ring (FontaineDdR)
theorem fil_of_ht {K : PadicCoeffField ℓ} {ρ : Γ ℓ → GL (Fin 2) (Qp ℓ)}
    (hr : IsRep K ρ) (hdr : MainClauses.ArithmeticGeometry.Ring.IsDeRham K ρ)
    (hT : ∀ τ : Γ ℓ, HasHT K.fixingSubgroup ρ τ {0,1}) :
    FontaineDdR K ρ ≤ DeRhamFiltrationTensor ℓ (Qp ℓ) 2 0 := by
  obtain ⟨A, _, _, F, _⟩ := Results.periodRings.2 ℓ 2 K ρ hr
  have fil := F hdr
  apply Period.full_filtration hr A fil
  intro τ
  obtain ⟨h,_,_,he,hh⟩ := fil.weights τ
  have ht : ({0,1} : Multiset ℤ) = h := (hh _).mp (hT τ)
  rw [← ht] at he
  constructor <;> rw [he] <;> decide

theorem HodgeDetAt.fil (h : HodgeDetAt P v ℓ) : FilDetAt P v ℓ := by
  intro lam t ht R hR e K ρ hread hr S N hw hn
  obtain ⟨hd,hT⟩ := h lam t ht R hR e K ρ hread hr S N hw hn
  refine ⟨hd,fun L hs => ?_⟩
  have hr' := PhiDescent.restrict_rep hr hs.le hs.finite
  have adm := (Results.periodRings.2 ℓ 2 L ρ hr').1
  exact fil_of_ht hr' (adm.semistable.2.2.mp hs.semistable).1 (hT L hs)

theorem good_of_hodge_det (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : NumberFieldES.Lie.RationalModel P D)
    (ram : RamifiedAt P D ℓ) (h : (ℓ : 𝓞 k) ∈ v.asIdeal → HodgeDetAt P v ℓ) :
    PotentiallyGoodAt P.A v := good_of_fil_det hp hb hi M ram fun he => (h he).fil

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.good_of_hodge_det
