import ESPeriodHTA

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


open MainClauses.ArithmeticGeometry.Ring (IsRep IsLocal)
variable {R : Gal((lf v).Kb/(lf v).K) →* GL (Fin 2) (PadicAlgCl ℓ)}
    {e : (lf v).Kb ≃+* PadicAlgCl ℓ}
    {t : GaloisGroup k →* GL (Fin 2) (PadicAlgCl ℓ)}

theorem reading_local (ht : IsRestriction t v R) (hr : IsLocalGaloisReading R e K ρ)
    (hK : IsRep K ρ) (τ : Γ ℓ) :
    ∃ j, IsLocal t j (K.map τ.toAlgHom) (fun g => ρ (τ⁻¹ * g * τ)) := by
  obtain ⟨j,hj,he⟩ := ht
  let i := τ.toRingEquiv.toRingHom.comp (e.toRingHom.comp j)
  let U := IntermediateField.adjoin ℚ_[ℓ] (Set.range fun x : k => i (algebraMap k _ x))
  have sub : U ≤ K.map τ.toAlgHom := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨x,rfl⟩
    refine ⟨e (j (algebraMap k _ x)),(hr.range _).mpr ⟨algebraMap k (lf v).K x,?_⟩,rfl⟩
    rw [hj]
  have back : K ≤ U.comap τ.toAlgHom := by
    let M := U.comap τ.toAlgHom
    have hmk : M ≤ K := by
      intro x hx
      obtain ⟨y,hy,heq⟩ := sub (show τ.toAlgHom x ∈ U from hx)
      exact τ.injective heq ▸ hy
    let : FiniteDimensional ℚ_[ℓ] K.toSubalgebra.toSubmodule := hK.finite
    let : FiniteDimensional ℚ_[ℓ] M.toSubalgebra.toSubmodule :=
      Submodule.finiteDimensional_of_le (show M.toSubalgebra.toSubmodule ≤ K.toSubalgebra.toSubmodule from hmk)
    have hcl : IsClosed (M : Set (Qp ℓ)) := M.toSubalgebra.toSubmodule.closed_of_finiteDimensional
    intro x hx
    obtain ⟨a,rfl⟩ := (hr.range x).mp hx
    apply (v.denseRange_algebraMap k).induction_on (p := fun z => e (algebraMap (lf v).K _ z) ∈ M) a
    · exact hcl.preimage hr.continuous
    · intro x
      change τ (e (algebraMap (lf v).K _ (algebraMap k (lf v).K x))) ∈ U
      rw [← hj x]
      exact IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨x,rfl⟩
  have hu : K.map τ.toAlgHom = U := by
    refine le_antisymm ?_ sub
    rintro _ ⟨x,hx,rfl⟩
    exact back hx
  refine ⟨i, hu, ?_⟩
  intro g s h
  let f := τ⁻¹ * g * τ
  have heq (z : AlgebraicClosure k) : e (j (s z)) = f (e (j z)) := by
    change e (j (s z)) = τ.symm (g (τ (e (j z))))
    exact (τ.eq_symm_apply).mpr (h z)
  have hfix : f ∈ K.fixingSubgroup := by
    intro x
    change f x.val = x.val
    have hh : U ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨a,rfl⟩
      have hg : g (i (algebraMap k _ a)) = i (algebraMap k _ a) := by
        rw [← h, s.commutes]
      intro u
      obtain ⟨m,hm⟩ := u.property
      change (u.val) (i (algebraMap k _ a)) = _
      rw [← hm]
      exact (MulAction.mem_stabilizer_iff.mp (Subgroup.zpow_mem (MulAction.stabilizer _ _)
        (show g ∈ MulAction.stabilizer _ _ from hg) m))
    have z : τ x.val ∈ U := back x.property
    have hg : g (τ x.val) = τ x.val := hh z ⟨g,Subgroup.mem_zpowers g⟩
    change τ.symm (g (τ x.val)) = x.val
    rw [hg, τ.symm_apply_apply]
  let u : Gal((lf v).Kb/(lf v).K) := {
    (e.trans f.toRingEquiv).trans e.symm with
    commutes' := by
      intro a
      have hz : f (e (algebraMap (lf v).K (lf v).Kb a)) = e (algebraMap (lf v).K (lf v).Kb a) :=
        hfix ⟨_, (hr.range _).mpr ⟨a,rfl⟩⟩
      exact (congrArg e.symm hz).trans (e.symm_apply_apply _) }
  exact (hr.eq f u (fun y => e.apply_symm_apply (f (e y)))).trans
    (he u s fun z => e.eq_symm_apply.mpr (heq z))
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.reading_local
