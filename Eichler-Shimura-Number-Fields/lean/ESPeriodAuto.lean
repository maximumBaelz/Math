import ESPeriodReadC
import ESFiltrationExtension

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


/-- A finite-order normalized determinant gives a nonzero period in Fil⁰
for the dual of the specified rank-two Tate constituent. -/
theorem periods_auto (ll : IsLocalLanglandsData a ε r)
    (lam : P.E →+* Qp ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) 2 t)
    (R : Gal((lf v).Kb/(lf v).K) →* GL (Fin 2) (PadicAlgCl ℓ))
    (hR : IsRestriction (dual t.toMonoidHom) v R)
    (e : (lf v).Kb ≃+* PadicAlgCl ℓ) (K : PadicCoeffField ℓ) (ρ : Γ ℓ → GL (Fin 2) (Qp ℓ))
    (hread : IsLocalGaloisReading R e K ρ) (hr : IsRep K ρ)
    (S : Γ ℓ → Matrix (Fin 2) (Fin 2) (Qp ℓ)) (N : Matrix (Fin 2) (Fin 2) (Qp ℓ))
    (hw : IsFontaineWeilDeligne K ρ S N) (hn : N ≠ 0)
    (hd : ∀ g ∈ K.fixingSubgroup, ∀ f : ℕ, 0 < f → HasDegree g f 0 →
     ∃ m : ℕ, 0 < m ∧ ((ℓ : Qp ℓ)^f * (S g).det)^m = 1) :
    ∃ L, IsSplitting K ρ L ∧ HasPeriod L ρ := by
  obtain ⟨L, hs, d, hmem, hne, hmono, hf⟩ := PhiDescent.period_of_det hr hw hn hd
  refine ⟨L,hs,⟨d,hmem,hne,hmono,hf,?_⟩⟩
  have base := base_filtration ll ht hR hread hr
  have hr' := PhiDescent.restrict_rep hr hs.le hs.finite
  have A := (Results.periodRings.2 ℓ 2 L ρ hr').1
  apply PhiDescent.filtration_baseChange hr hs.le hs.finite base
  apply A.overK_le.2.1
  refine Submodule.subset_span ⟨1,L.one_mem,d,hmem,?_⟩
  rw [map_one, ← Algebra.TensorProduct.one_def, one_smul]
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.periods_auto
