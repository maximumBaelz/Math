import ESNormExcludeA
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Qb Zb IsFrob)
open WeilDeligneTheory (ptV Pt WeilDeligneRep₂ LocalInertiaGroup)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open NumberFieldES.Conductor (J)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open Ramification
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {ℓ : ℕ} [Fact ℓ.Prime]


open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open AutomorphicRepresentation (Fam)
open Upstream

variable {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}



open ESFrobenius Conductor
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm


open MainClauses.ArithmeticGeometry.Place

/-- Local equations indexed by odd primes and 4, without local Galois groups or reduction
data. For each equation the witnessing coefficient place may be chosen independently. -/
def NormCover (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D] (v : Place k) : Prop :=
  ∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ v.asIdeal →
  ∀ n c : ℕ, obstructionOrder n →
    ((c = 1 ∧ p ∣ n) ∨ (c = Ideal.absNorm v.asIdeal ∧ (p ∣ n ∨ n ∣ Ideal.absNorm v.asIdeal + 1))) →
    LocalNorm P D v n c

theorem comm_of_norms (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ) (hw : Trivial π)
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (hU : IsRec (motivic π) v U) (norms : NormCover P D v) :
    ∀ u z, U.ρ u * U.ρ z = U.ρ z * U.ρ u := by
  obtain ⟨hI,hF⟩ := parameter_determinants hp hw hb hU
  obtain ⟨p,f,F,hf,hp',hP,hpos,hq,hfin,hunit,φ,W,hn,hwild,hcyc',ht,he⟩ := weil_data (ptV k v) U
  have hov : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
  have hpI : (p : 𝓞 k) ∈ v.asIdeal := by
    rw [← hov]
    change algebraMap (𝓞 k) Zb (p : 𝓞 k) ∈ (ptV k v).P
    rwa [map_natCast]
  have hnorm := norms p hp' hpI
  let _ : Fact p.Prime := ⟨hp'⟩
  let ρ := weilInertia (ptV k v) U
  let R := (Units.coeHom _).comp ρ.range.subtype
  let w : (ptV k v).W := ⟨F, Subgroup.subset_closure hf⟩
  let j := U.ρ w
  have hj : Function.Injective R := fun _ _ h => Subtype.ext (Units.ext h)
  have hd (u : ρ.range) : (R u).det = 1 := by
    obtain ⟨z, rfl⟩ := ρ.rangeRestrict_surjective u
    exact hI (Subgroup.inclusion (in_weil_group (ptV k v)) z) z.property
  have hcyc : IsCyclic ρ.range := by
    apply ESWild.inertia_cyclic R hj hd W hwild
    intro u y hu h
    have hlo : 2 < orderOf u ∧ obstructionOrder (orderOf u) ∧ p ∣ orderOf u := by
      split at hu
      · exact ⟨by omega, .inr hu, by subst p; rw [hu]; decide⟩
      · rw [hu]
        exact ⟨by have := hp'.two_le; omega, .inl ⟨hp',hp'.odd_of_ne_two (by assumption)⟩,dvd_refl _⟩
    obtain ⟨z,rfl⟩ := ρ.rangeRestrict_surjective y
    let b := Subgroup.inclusion (in_weil_group (ptV k v)) z
    apply exclude_inversion hp hb hi M ll link hU hI u hlo.1 b (.inl z.property)
      (by simpa using hI b z.property) (hnorm _ 1 hlo.2.1 (.inl ⟨rfl,hlo.2.2⟩))
    change R (ρ.rangeRestrict z) * R u = R (u⁻¹) * R (ρ.rangeRestrict z)
    rw [←map_mul,←map_mul,mul_inv_eq_iff_eq_mul.mp h]
  have hno (u : ρ.range) (hu : obstructionOrder (orderOf u))
      (hor : p ∣ orderOf u ∨ orderOf u ∣ p^f + 1) : φ u ≠ u⁻¹ := by
    intro heq
    have hlo : 2 < orderOf u := by
      rcases hu with ⟨h1,⟨m,hm⟩⟩ | h4
      · have := h1.two_le
        omega
      · omega
    rw [hq] at hor
    apply exclude_inversion hp hb hi M ll link hU hI u hlo w⁻¹ (.inr (by simpa [w] using hf))
      (hF F hf) (hnorm _ _ hu (.inr ⟨rfl,hor⟩))
    have hju : j * R (u⁻¹) = R u * j := by
      have hz := he (u⁻¹)
      rw [map_inv,heq,inv_inv] at hz
      exact hz
    have hinv : j * U.ρ w⁻¹ = 1 := by unfold j; rw [←map_mul,mul_inv_cancel,map_one]
    apply hunit.mul_left_cancel
    change j * (U.ρ w⁻¹ * R u) = j * (R (u⁻¹) * U.ρ w⁻¹)
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hju,Matrix.mul_assoc (R u),hinv,one_mul,mul_one]
  obtain ⟨_, hjc, _⟩ := frobenius_on_cyclic hp' R hj hd W hwild φ j hunit he ht hno
  exact weil_commute (ptV k v) F hf U hcyc (fun u => (hjc u).eq)

theorem by_norms {I : Ideal (𝓞 k)} (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π)
    (good : PotentiallyGoodAt P.A v) (norms : NormCover P D v) :
    PrincipalAt P r ψ v ∧ Even (orderAt I v) := by
  have hb := h.matched.1
  have hi := h.matched.2.2.2.2.1
  obtain ⟨U,hU,hI,_⟩ := matched_parameter (v := v) hp hw hb
  have hc := comm_of_norms hp hb hi M ll link hw hU norms
  refine ⟨link.principal_of_motivic ll hb good U hU hc, ?_⟩
  have hz := (link.good_iff_motivic ll hb U hU).mp good
  obtain ⟨V,hV,hn,hc',hd⟩ := Untwist.motivic_to_unitary U hU hz
    (fun u z _ _ => hc u z) hI
  exact form_even_inertia hp V hV (h.exactIdeal.2 v) hn hc' hd

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.comm_of_norms
#print axioms NumberFieldES.TateAction.by_norms

