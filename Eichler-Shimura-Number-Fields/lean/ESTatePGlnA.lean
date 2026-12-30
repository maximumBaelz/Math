import ESTatePeriodB
import ESTateMonoA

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
private theorem ss_irred {G E : Type} [Group G] [Field E]
    (τ : G →* GL (Fin 2) E) (h : IsIrreducible τ) : IsSemisimple τ := by
  intro W hW
  rcases h.2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, ?_, isCompl_top_bot⟩
    intro g w hw
    rw [Submodule.mem_bot] at hw ⊢
    simp [hw]

private theorem fam_refl (ψ : Fam k 2) : ψ.Iso ψ := by
  constructor
  · intro v
    exact ⟨1, by simp, fun _ => by simp⟩
  · exact fun τ => ⟨Representation.Equiv.refl _⟩

/-- The period test only involves actual slope-zero periods of the dual
Tate constituent at the residue characteristic. -/
def PeriodsAt (P : Pair k ℂ) (v : Place k) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (lam : P.E →+* Qp p) (t : Rep k p 2),
  Constituent P.A (fun e => lam (P.toImageField e)) 2 t →
  ∀ R, IsRestriction (dual t.toMonoidHom) v R →
  ∀ e K ρ, IsLocalGaloisReading R e K ρ → IsRep K ρ →
  ∀ S N, IsFontaineWeilDeligne K ρ S N → N ≠ 0 →
    ∃ L, IsSplitting K ρ L ∧ HasPeriod L ρ

theorem extract_p (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hb : Belongs P π) (hi : P.Index 2)
    (above : (ℓ : 𝓞 k) ∈ v.asIdeal) (hn : (ψ.fin v).N ≠ 0)
    (per : PeriodsAt P v ℓ)
    (lam : P.E →+* PadicAlgCl ℓ) :
    ∃ (t : Rep k ℓ 2), Constituent P.A (fun e => lam (P.toImageField e)) 2 t ∧
      ∃ g : GaloisGroup k, (t g).val ≠ 1 ∧ ∃ y, y ≠ 0 ∧ (t g).val *ᵥ y = y := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  have words := Results.words.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 k
  have hc := (Results.galois_to_automorphic a ε r ll k).1.2.1
  obtain ⟨ι, he⟩ := ((((h.2.2.2.1 k).1.part P 2 ℓ hi).2 lam).1)
  obtain ⟨w,hwπ,hw⟩ := link.system
  obtain ⟨D, _, hD⟩ := link.belongs.2
  obtain ⟨m, ⟨t, ht⟩, _, hs⟩ := hD ℓ ι.symm
  have H := hs t ht
  have hss := ss_irred _ (H.cuspidal.mpr link.belongs.1)
  have hψ := hc ℓ _ ι.symm _ ψ H.geometric.1 hw.1 ((H.matching ψ hw.1).mpr (fam_refl _))
  have hw' := words.2.2 ℓ |>.2 _ _ H.geometric.1.continuous
  have hLam (e : P.A.Centre) : lam (P.toImageField e) = ι.symm.symm (P.φ e) := he _
  have ht' : Constituent P.A (fun e => lam (P.toImageField e)) m t := by
    rw [funext hLam]
    exact ht
  have hmatch := ((h.2.2.1 k).2.2 w π hwπ).2.2 P
  have hm := ((h.1.2 k).rank P w 2 (hmatch.mpr hb) hi ℓ lam 2 m t ht').2
  subst m
  refine ⟨t, ht', ?_⟩
  obtain ⟨V, R, hR, hV⟩ := (hψ.character v).1
  have iso := hψ.semisimple hss v V ⟨R, hR, hV⟩
  have hn' : V.N ≠ 0 := by
    intro hz
    obtain ⟨X, hx, _⟩ := iso
    apply hn
    apply X.isUnit.mul_left_inj.mp
    simpa [hz] using hx
  obtain ⟨e,K,ρ,read,S,_,font⟩ := (hV.resolve_left fun h => h.1 above).2
  have rep := ((hw'.above v R hR above).2 e K ρ read).1
  obtain ⟨L,spl,hper⟩ := per lam t ht' R hR e K ρ read rep S V.N font hn'
  have functors := (Results.periodRings.2 ℓ 2 K ρ rep).2.2.1
  obtain ⟨b, hwd⟩ := functors.choices S V.N font L 1 spl
  exact global_of_period hR read spl hwd hn' hper

variable (L : Type) [Field L] [CharZero L] [Algebra P.E L]
  [Algebra ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] L]

theorem nonzero_splits_p (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hb : Belongs P π) (hi : P.Index 2)
    (M : NumberFieldES.Lie.RationalModel P D) (above : (ℓ : 𝓞 k) ∈ v.asIdeal)
    (hn : (ψ.fin v).N ≠ 0) (per : PeriodsAt P v ℓ) :
    Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  let : NumberField P.E := ((h.2.2.2.1 k).1.form P).1
  have hc := (h.2.1 a ε r ll k).1.1
  let i : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let : Algebra L (PadicAlgCl ℓ) := i.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[ℓ] L (PadicAlgCl ℓ) :=
    IsScalarTower.of_algebraMap_eq (fun u => (i.commutes u).symm)
  let lam := i.toRingHom.comp (algebraMap P.E L)
  obtain ⟨t, ht, g, hne, x, hx, he⟩ := extract_p ll link hb hi above hn per lam
  exact split_fixed L hc M hi t ht g hne x hx he

theorem good_of_periods (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : NumberFieldES.Lie.RationalModel P D)
    (ram : RamifiedAt P D ℓ) (per : (ℓ : 𝓞 k) ∈ v.asIdeal → PeriodsAt P v ℓ) :
    PotentiallyGoodAt P.A v := by
  by_cases h : (ℓ : 𝓞 k) ∈ v.asIdeal
  · obtain ⟨L, _, _, _, _, _, hns⟩ := ram
    obtain ⟨a,ε,r,ll,ψ,link⟩ := Upstream.linked_from_gln hp hb
    apply (link.reduction v).2.mpr
    by_contra hn
    exact hns (nonzero_splits_p L ll link hb hi M h hn (per h))
  · exact good_of_ramified hp hb hi M ram h

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.good_of_periods
