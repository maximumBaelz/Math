import ESFieldDescent
import ESPositiveConductor
import ESArtinWeight
import ESCyclotomic
import ESCyclic

/-!
# Traces of inertia at a bad prime

Compatibility under coefficient conjugation forces each inertia trace
to lie in the coefficient field. An element of prime order p then
requires p − 1 to divide twice the degree of this field.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Gal Qb)
open WeilDeligneTheory (Pt LocalInertiaGroup WeilDeligneRep₂ ch subgroupExtendByZero₃ ptV)
open MainClauses.ArithmeticGeometry.AbelianModularity (motivic conjugate Belongs)
open AbelianMotives.ClassicalResults₂.WeightOneSystems
  (FormExponent IsRec LocalGlobalCompatibilityAt)
open MainClauses.AbelianCuspForms (Place Pair)
open AutomorphicTensorProduct (CF)
open scoped Classical

namespace NumberFieldES.Conductor

local instance : IsGalois ℚ Qb := IsGalois.mk

variable {x : Pt} {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a p : ℕ}

theorem self_conjugate_trace (hL : WeilDeligneTheory.T.ParFacts)
    (hP : Belongs P π) (hc : LocalGlobalCompatibilityAt P π v)
    (hrk : π.rk = 2) (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2)
    (hr : IsRec (motivic π) v U) (g : (ptV k v).W)
    (s : ℂ ≃+* ℂ) (hs : ∀ a : P.E, s (a : ℂ) = (a : ℂ)) :
    s (U.ρ g).trace = (U.ρ g).trace := by
  have he : s.toRingHom.comp P.E.subtype = P.E.subtype := RingHom.ext hs
  have h' : Belongs (conjugate P (s.toRingHom.comp P.E.subtype)) π := by
    rw [he]
    exact hP
  have hc' := (hc.conjugates s π h').2
  rw [hrk] at hc'
  have heq := (hc' U hr).2.trans hr.2.symm
  have hf := (hL.chP (ptV k v) 2 (U.map s.toRingHom)).symm.trans
    ((congrArg (WeilDeligneTheory.chP (ptV k v)) heq).trans (hL.chP (ptV k v) 2 U))
  have hg := congrFun hf g.val
  unfold ch subgroupExtendByZero₃ at hg
  rw [dite_eq_left g.property, dite_eq_left g.property] at hg
  exact (AddMonoidHom.map_trace s.toRingHom (U.ρ g)).trans hg

private theorem inertia_finite (U : WeilDeligneRep₂ x.k x.P ℂ 2) (hw : J x ≤ x.W) :
    Finite ((U.ρ.comp (Subgroup.inclusion hw)).toHomUnits.range) := by
  obtain ⟨N, hN, ht⟩ := U.smooth
  have hi : (Gal N).FiniteIndex := ⟨by
    rw [CharactersWithLocalConditions.Gal, ← N.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'⟩
  let f := (U.ρ.comp (Subgroup.inclusion hw)).toHomUnits
  have hk : f.ker.FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (J x))
    intro g hg
    apply Units.ext
    exact ht _ g.property hg
  exact Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange f).surjective

theorem inertia_prime_to (E : Subfield ℂ) [NumberField E]
    (U : WeilDeligneRep₂ x.k x.P ℂ 2) (hw : J x ≤ x.W)
    (hd : ∀ g : x.W, g.val ∈ J x → (U.ρ g).det = 1)
    (htr : ∀ g : x.W, ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a : ℂ) = (a : ℂ)) →
      σ (U.ρ g).trace = (U.ρ g).trace)
    (hp : p.Prime) (hn : ¬ p - 1 ∣ 2 * Module.finrank ℚ E) :
    ∃ m : ℕ, ¬ p ∣ m ∧ ∀ g : x.W, g.val ∈ J x → U.ρ g ^ m = 1 := by
  let f := (U.ρ.comp (Subgroup.inclusion hw)).toHomUnits
  let ρ : f.range →* Matrix (Fin 2) (Fin 2) ℂ := (Units.coeHom _).comp f.range.subtype
  have : Finite f.range := inertia_finite U hw
  have hi : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hdet (y : f.range) : (ρ y).det = 1 := by
    obtain ⟨g, rfl⟩ := f.rangeRestrict_surjective y
    exact hd _ g.property
  refine ⟨Nat.card f.range, ?_, ?_⟩
  · intro hpm
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := f.range) p hpm
    obtain ⟨ζ, hζ, hτ⟩ := Block.primitive_trace ρ hi hdet y
    rw [hy] at hζ
    have hi' : IsIntegral E (ρ y).trace := by
      rw [hτ]
      exact ((hζ.isIntegral hp.pos).add (hζ.inv.isIntegral hp.pos)).tower_top
    have hfix : ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a : ℂ) = (a : ℂ)) →
        σ (ρ y).trace = (ρ y).trace := by
      obtain ⟨g, rfl⟩ := f.rangeRestrict_surjective y
      exact htr (Subgroup.inclusion hw g)
    obtain ⟨t, ht⟩ := descent_trace E (ρ y).trace hi' hfix
    apply hn
    rw [← Nat.totient_prime hp]
    exact GoodReduction.totient_dvd_twice_degree hp.ne_zero hζ (ht.trans hτ)
  · intro g hg
    let y := f.rangeRestrict ⟨g.val, hg⟩
    exact (map_pow ρ y (Nat.card f.range)).symm.trans
      ((congrArg ρ pow_card_eq_one').trans (map_one ρ))

theorem positive_two [NumberField P.E] (hP : Belongs P π)
    (hc : LocalGlobalCompatibilityAt P π v) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hN : U.N = 0) (hd : ∀ g : (ptV k v).W, g.val ∈ J (ptV k v) → (U.ρ g).det = 1)
    (ha : FormExponent π v a) (hpos : a ≠ 0) (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hn : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E) : a = 2 := by
  obtain ⟨m, hm, ht⟩ := inertia_prime_to P.E U (in_weil_group _) hd
    (self_conjugate_trace Results.words.1.2.2.2.1.classes hP hc hrk U hr) hp hn
  have hq : (p : 𝓞 Qb) ∈ (ptV k v).P := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 Qb)), ← Ideal.mem_comap]
    change (p : 𝓞 k) ∈ (ptV k v).P.under (𝓞 k)
    have he : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
    rw [he]
    exact hv
  exact motivic_tame_two hrk U hr hN hd ha hpos hp hm ht (wild_weight hp hq)

end NumberFieldES.Conductor
