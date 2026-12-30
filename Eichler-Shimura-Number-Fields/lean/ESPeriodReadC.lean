import ESReadA
import ESHTConjugate
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open PadicHodge TensorProduct Matrix Module
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical
namespace NumberFieldES.Period


variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {ρ : Γ p → GL (Fin 2) (Qp p)}

lemma decreasing (laws : Laws p) :
    DeRhamFiltrationTensor p (Qp p) 2 1 ≤ DeRhamFiltrationTensor p (Qp p) 2 0 := by
  have h : deRhamFiltration p 1 ≤ deRhamFiltration p 0 := by
    rintro _ ⟨y,rfl⟩
    refine ⟨crisPlus p (tC p) * y,?_⟩
    rw [zpow_one, zpow_zero, Units.val_one, one_mul, map_mul, laws.deRham.2.2.2.2.2.2]
  intro x hx i hi
  exact Submodule.baseChange_mono (Qp p) h (hx i hi)
  
lemma cnt (m : Multiset ℤ) (h : ∀ z ∈ m, z = 0 ∨ z = 1) :
    m.count 0 + m.count 1 = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    specialize ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    rcases h a (Multiset.mem_cons_self a m) with rfl | rfl <;>
      simp <;> omega

theorem full_piece_any (laws : Laws p) (τ : Γ p) (hfin : FiniteDimensional (Qp p) (FontaineDdR K ρ))
    (dim : finrank (Qp p) (deRhamEmbeddingPart K ρ τ) = 2)
    (hz : gradedPieceDim (deRhamEmbeddingPart K ρ τ) 0 +
      gradedPieceDim (deRhamEmbeddingPart K ρ τ) 1 = 2) :
    deRhamEmbeddingPart K ρ τ ≤ DeRhamFiltrationTensor p (Qp p) 2 0 := by
  let M := deRhamEmbeddingPart K ρ τ
  let : FiniteDimensional (Qp p) M := Submodule.finiteDimensional_of_le
    (show M ≤ FontaineDdR K ρ from inf_le_left)
  let Q := M ⊓ DeRhamFiltrationTensor p (Qp p) 2 0
  have le : Q ≤ M := inf_le_left
  let : FiniteDimensional (Qp p) Q := Submodule.finiteDimensional_of_le le
  have dec : finrank (Qp p) ↥(M ⊓ DeRhamFiltrationTensor p (Qp p) 2 1) ≤ finrank (Qp p) Q :=
    Submodule.finrank_mono (inf_le_inf_left _ (decreasing laws))
  have eq : Q = M := by
    refine Submodule.eq_of_le_of_finrank_le le ?_
    unfold gradedPieceDim at hz
    change finrank (Qp p) (deRhamEmbeddingPart K ρ τ) ≤
      finrank (Qp p) ↥(deRhamEmbeddingPart K ρ τ ⊓ DeRhamFiltrationTensor p (Qp p) 2 0)
    rw [show (0 : ℤ) + 1 = 1 by decide] at hz
    rw [dim]
    exact (show ∀ a b c : ℕ, b ≤ a → a-b+(b-c)=2 → 2 ≤ a by omega) _ _ _ dec hz
  exact inf_eq_left.mp eq

private def coeffFull (a : Qp p) : Module.End (Qp p) (Fin 2 → Qp p ⊗[ℤ_[p]] BdR p) :=
  (((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p a) • LinearMap.id)

theorem eigenFull (s : K →ₐ[ℚ_[p]] Qp p) (a : K) :
    deRhamEmbeddingPart K ρ (extend s) ≤ (coeffFull a).eigenspace (s a) := by
  refine inf_le_of_right_le (Submodule.span_le.mpr ?_)
  intro d hd
  apply Module.End.mem_eigenspace_iff.mpr
  rw [← extend_apply s a]
  exact hd a a.property

theorem full_any (laws : Laws p) (hr : IsRep K ρ) (adm : Admissibility K ρ) (fil : Filtration K ρ)
    (hw : ∀ τ, gradedPieceDim (deRhamEmbeddingPart K ρ τ) 0 +
        gradedPieceDim (deRhamEmbeddingPart K ρ τ) 1 = 2) :
    FontaineDdR K ρ ≤ DeRhamFiltrationTensor p (Qp p) 2 0 := by
  let : FiniteDimensional ℚ_[p] K := hr.finite
  let U (s : K →ₐ[ℚ_[p]] Qp p) := deRhamEmbeddingPart K ρ (extend s)
  have dim (s) : finrank (Qp p) (U s) = 2 := (fil.weights (extend s)).choose_spec.2.1
  exact cover U _ _ adm.finite.2.2 (fun _ => inf_le_left) dim
    (fun a => ⟨coeffFull a,fun s => eigenFull s a⟩) adm.le.2
    (fun s => full_piece_any laws (extend s) adm.finite.2.2 (dim s) (hw _))
end NumberFieldES.Period

open NumberField MainClauses.AbelianCuspForms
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


open MainClauses.ArithmeticGeometry.Ring (FontaineDdR)
theorem base_filtration (ll : IsLocalLanglandsData a ε r)
    {lam : P.E →+* Qp ℓ} {t : Rep k ℓ 2} {d : ℕ}
    (hc : Constituent P.A (fun z => lam (P.toImageField z)) d t)
    (ht : IsRestriction (dual t.toMonoidHom) v R) (hr : IsLocalGaloisReading R e K ρ)
    (hK : IsRep K ρ) :
    FontaineDdR K ρ ≤ DeRhamFiltrationTensor ℓ (Qp ℓ) 2 0 := by
  let P' : Pair k (PadicAlgCl ℓ) := {
    A := P.A
    simple := P.simple
    φ := fun e => lam (P.toImageField e)
    map_one := fun e he => by rw [show P.toImageField e = 1 from Subtype.ext (P.map_one e he), map_one]
    map_add := fun u w z h => by
      rw [show P.toImageField z = P.toImageField u + P.toImageField w from
        Subtype.ext (P.map_add u w z h),map_add]
    map_mul := fun u w z h => by
      rw [show P.toImageField z = P.toImageField u * P.toImageField w from
        Subtype.ext (P.map_mul u w z h),map_mul] }
  have H := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ι⟩ := ((H.2.2.2.1 k).1.complex ℓ)
  have conv := (H.2.1 a ε r ll k).2.2.2.2 ℓ 2 ι t hc.2.1
  obtain ⟨geo,_,support⟩ := conv.mp ⟨P',d,hc⟩
  have raw := Results.words.2.2.2.2.2.2.2.2.2.2.2.1
  have words := (raw.2.2.2 k).2.2 ℓ |>.2 _ _ geo.continuous
  have allFields := raw.1 k ℓ 2 _ geo.continuous
  have dr := allFields.2.2.2.1.mp geo.deRham
  have hk := Results.periodRings.2 ℓ 2 K ρ hK
  have hdr : MainClauses.ArithmeticGeometry.Ring.IsDeRham K ρ := by
    obtain ⟨i,hi⟩ := reading_local ht hr hK 1
    have he := dr i _ _ hi
    have hmap : K.map (1 : Γ ℓ).toAlgHom = K := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz
      · exact fun hx => ⟨_,hx,rfl⟩
    rw [hmap] at he
    simpa using he
  have F := hk.2.2.2.1 hdr
  apply Period.full_any (Results.periodRings.1 ℓ).2.2.1 hK hk.1 F
  intro τ
  obtain ⟨i,hi⟩ := reading_local ht hr hK τ
  have hd := dr i _ _ hi
  have rep := allFields.2.2.1 i _ _ hi
  have F' := (Results.periodRings.2 ℓ 2 _ _ rep).2.2.2.1 hd
  obtain ⟨m,hm,_,he,hh⟩ := F'.weights 1
  have hw := (words.weights i _ _ hi hd m).mpr he
  obtain ⟨m',_,_,he',hh'⟩ := F.weights τ
  have hm' : m = m' := (hh' m).mp ((PhiDescent.ht_fld K ρ τ m).mpr ((hh m).mpr rfl))
  rw [he', he', ← hm',Period.cnt m (support i m hw),hm]
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.base_filtration
