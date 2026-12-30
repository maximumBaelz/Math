import ESTatePGlnA
import ESWeilDet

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

def FilDetAt (P : Pair k ℂ) (v : Place k) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (lam : P.E →+* Qp p) (t : Rep k p 2),
  Constituent P.A (fun e => lam (P.toImageField e)) 2 t →
  ∀ R, IsRestriction (dual t.toMonoidHom) v R →
  ∀ e K ρ, IsLocalGaloisReading R e K ρ → IsRep K ρ →
  ∀ S N, IsFontaineWeilDeligne K ρ S N → N ≠ 0 →
   (∀ g ∈ K.fixingSubgroup, ∀ f : ℕ, 0 < f → HasDegree g f 0 →
     ∃ m : ℕ, 0 < m ∧ ((p : Qp p)^f * (S g).det)^m = 1) ∧
   (∀ L, IsSplitting K ρ L → MainClauses.ArithmeticGeometry.Ring.FontaineDdR L ρ ≤
      DeRhamFiltrationTensor p (Qp p) 2 0)

theorem periods_of_fil_det (h : FilDetAt P v ℓ) : PeriodsAt P v ℓ := by
  intro lam t ht R hR e K ρ hread hr S N hw hn
  obtain ⟨hd, htate⟩ := h lam t ht R hR e K ρ hread hr S N hw hn
  obtain ⟨L, hs, d, hmem, hne, hmono, hf⟩ := PhiDescent.period_of_det hr hw hn hd
  refine ⟨L,hs,⟨d,hmem,hne,hmono,hf,?_⟩⟩
  have hr' := PhiDescent.restrict_rep hr hs.le hs.finite
  obtain ⟨A, _, _, F, _⟩ := Results.periodRings.2 ℓ 2 L ρ hr'
  apply htate L hs
  apply A.overK_le.2.1
  refine Submodule.subset_span ⟨1,L.one_mem,d,hmem,?_⟩
  rw [map_one, ← Algebra.TensorProduct.one_def, one_smul]

theorem good_of_fil_det (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : NumberFieldES.Lie.RationalModel P D)
    (ram : RamifiedAt P D ℓ) (h : (ℓ : 𝓞 k) ∈ v.asIdeal → FilDetAt P v ℓ) :
    PotentiallyGoodAt P.A v :=
  good_of_periods hp hb hi M ram (fun e => periods_of_fil_det (h e))

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.good_of_fil_det
