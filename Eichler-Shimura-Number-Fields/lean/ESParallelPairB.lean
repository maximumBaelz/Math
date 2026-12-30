import ESRatioB
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm

open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry (dual IsSemisimple IsIrreducible)
open MainClauses.ArithmeticGeometry.FunctorialOperations (IsAlgebraic)
open MainClauses.ArithmeticGeometry.Field (HasWeights)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open SectionsAndComplements.Close.FunctorialLifts
open NumberFieldES.Upstream (Linked)
open scoped Classical
namespace NumberFieldES.TateAction

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

namespace DetLift

open AbelianMotives.ClassicalResults₂.WeightOneSystems (ForParts)
private theorem ss_irred {G E : Type} [Group G] [Field E]
    (τ : G →* GL (Fin 2) E) (h : IsIrreducible τ) : IsSemisimple τ := by
  intro W hW
  rcases h.2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, ?_, isCompl_top_bot⟩
    intro g w hw
    rw [Submodule.mem_bot] at hw ⊢
    simp [hw]

theorem parallel_pair (link : Linked ε r P π ψ) (hp : ParallelTwo π) (hb : Belongs P π)
    (ι : PadicAlgCl ℓ ≃+* ℂ) :
    ∃ ρ : AdicRepresentation k ℓ 2, Corresponds r ι ρ ψ ∧
      ∀ e, HasWeights ρ e ((0:ℤ) ::ₘ 1 ::ₘ 0) := by
  obtain ⟨w, _, hw⟩ := link.system
  obtain ⟨D, _, hD⟩ := link.belongs.2
  obtain ⟨d, ⟨t, ht⟩, _, hs⟩ := hD ℓ ι
  have H := hs t ht
  have hss := ss_irred _ (H.cuspidal.mpr link.belongs.1)
  have hrefl : ψ.Iso ψ :=
    ⟨fun _ => ⟨1,by simp,fun _ => by simp⟩,fun _ => ⟨Representation.Equiv.refl _⟩⟩
  refine ⟨dual t.toMonoidHom, ⟨H.geometric.1,hss,hw.1,(H.matching ψ hw.1).mpr hrefl⟩,?_⟩
  intro e
  obtain ⟨ex, loc, _⟩ := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k
  obtain ⟨c⟩ := ex.closure
  let lam := ι.symm.toRingHom.comp P.E.subtype
  let b := e.comp c.toRingEquiv.toRingHom
  let τ := ι.toRingHom.comp (e.comp (algebraMap k _))
  have he (x : k) : b x = ι.symm (τ x) := by
    change e (c (algebraMap k _ x)) = ι.symm (ι (e (algebraMap k _ x)))
    rw [c.commutes,ι.symm_apply_apply]
  have hW := ((loc P π hb).2 ℓ lam c 2 d t ht).2.2 ι.symm (fun _ => rfl) τ b he
  rw [hp.2.2] at hW
  have hc : ((1 / 2 : ℂ) ::ₘ -1 / 2 ::ₘ 0).count (-1 / 2) = 1 := by
    have hne : (1 / 2 : ℂ) ≠ -1 / 2 := by norm_num
    rw [Multiset.count_cons_of_ne hne.symm,Multiset.count_cons_self,Multiset.count_zero]
  rw [hc] at hW
  obtain ⟨x,a,ha,hs⟩ := (hW ((0:ℤ) ::ₘ 1 ::ₘ 0)).mpr (by rfl)
  refine ⟨x,a,ha,?_⟩
  filter_upwards [hs] with g h
  obtain ⟨s,he',hh⟩ := h
  refine ⟨c.autCongr s,?_,hh⟩
  intro y
  obtain ⟨z,rfl⟩ := c.surjective y
  change e (c (s (c.symm (c z)))) = g (e (c z))
  rw [c.symm_apply_apply]
  exact he' z

end DetLift
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.DetLift.parallel_pair
