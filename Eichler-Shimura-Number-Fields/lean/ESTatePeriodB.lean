import ESTateGln
import ESPeriodFlatE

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

variable {K L : PadicCoeffField ℓ} {ρ : Γ ℓ → GL (Fin 2) (Qp ℓ)}

theorem reading_element {x : LF} {R : Gal(x.Kb/x.K) →* GL (Fin 2) (PadicAlgCl ℓ)}
    {e : x.Kb ≃+* PadicAlgCl ℓ} (hr : IsLocalGaloisReading R e K ρ)
    (g : Γ ℓ) (hg : g ∈ K.fixingSubgroup) : ∃ s, ρ g = R s := by
  let s : Gal(x.Kb/x.K) := {
    (e.trans g.toRingEquiv).trans e.symm with
    commutes' := by
      intro a
      change e.symm (g (e (algebraMap x.K x.Kb a))) = algebraMap x.K x.Kb a
      have hz : g (e (algebraMap x.K x.Kb a)) = e (algebraMap x.K x.Kb a) :=
        hg ⟨_, (hr.range _).mpr ⟨a,rfl⟩⟩
      rw [hz, e.symm_apply_apply]
  }
  exact ⟨s, hr.eq g s (fun y => e.apply_symm_apply (g (e y)))⟩

theorem transpose_fixed {Ω : Type} [Field Ω] {A : Matrix (Fin 2) (Fin 2) Ω}
    {x : Fin 2 → Ω} (hx : x ≠ 0) (he : A *ᵥ x = x) :
    ∃ y : Fin 2 → Ω, y ≠ 0 ∧ Aᵀ *ᵥ y = y := by
  have h : (A - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨x,hx,by rw [sub_mulVec, one_mulVec, he, sub_self]⟩
  obtain ⟨y,hy,hs⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show (Aᵀ-1).det = 0 by
      rw [← transpose_one (α := Ω) (n := Fin 2), ← transpose_sub, det_transpose,h])
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hs
  exact ⟨_,hy,hs⟩

structure HasPeriod (L : PadicCoeffField ℓ) (ρ : Γ ℓ → GL (Fin 2) (Qp ℓ)) : Prop where
  witness : ∃ d : Fin 2 → Qp ℓ ⊗[ℤ_[ℓ]] Bst ℓ, d ∈ FontaineDst L ρ ∧ d ≠ 0 ∧
    mono ℓ (Qp ℓ) 2 d = 0 ∧ semistableFrobenius ℓ (Qp ℓ) 2 d = d ∧
    semistableToDeRham ℓ (Qp ℓ) 2 d ∈ DeRhamFiltrationTensor ℓ (Qp ℓ) 2 0

theorem global_of_period {t : Rep k ℓ 2}
    {U : Gal((lf v).Kb/(lf v).K) →* GL (Fin 2) (PadicAlgCl ℓ)}
    {e : (lf v).Kb ≃+* PadicAlgCl ℓ} {R : Γ ℓ → Matrix (Fin 2) (Fin 2) (Qp ℓ)}
    {N : Matrix (Fin 2) (Fin 2) (Qp ℓ)} {τ : Γ ℓ}
    {b : (Fin 2 → Qp ℓ) →ₗ[Qp ℓ] Fin 2 → Qp ℓ ⊗[ℤ_[ℓ]] Bst ℓ}
    (hr : IsRestriction (dual t.toMonoidHom) v U)
    (read : IsLocalGaloisReading U e K ρ)
    (hs : IsSplitting K ρ L) (hw : IsFontaineWeilDeligneWith K ρ R N L τ b)
    (hn : N ≠ 0) (hper : HasPeriod L ρ) :
    ∃ g : GaloisGroup k, (t g).val ≠ 1 ∧ ∃ y, y ≠ 0 ∧ (t g).val *ᵥ y = y := by
  obtain ⟨rings, functors⟩ := Results.periodRings
  obtain ⟨_,_,laws,cr,_,reg⟩ := rings ℓ
  obtain ⟨d, hd, hne, hm, hf, ht⟩ := hper.witness
  obtain ⟨x, hx, ha⟩ := Period.fixed_vector laws cr reg d hd hne hm hf ht
  obtain ⟨g,hg,hnot⟩ := Period.nonidentity functors hs hw hn
  have hg' : g ∈ K.fixingSubgroup := IntermediateField.fixingSubgroup_le hs.le hg
  obtain ⟨s, hs'⟩ := reading_element read g hg'
  obtain ⟨σ, hσ⟩ := lift_element hr s
  have he : (t σ⁻¹).val = (ρ g).valᵀ := by
    rw [hs', hσ, map_inv]
    exact (transpose_transpose _).symm
  refine ⟨σ⁻¹, ?_, ?_⟩
  · rw [he]
    exact fun h => hnot (by rw [← transpose_transpose (ρ g).val, h, transpose_one])
  · rw [he]
    exact transpose_fixed hx (ha g hg)

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.global_of_period
