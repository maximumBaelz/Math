import ESBadConductor
import ESFrobenius

/-!
A numerical restriction on Frobenius inversion. Every inertia element
of the two-dimensional motivic parameter has a primitive eigenvalue.
Conjugation compatibility puts its trace in the coefficient field.
No descent of the two-dimensional representation is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Gal Qb)
open WeilDeligneTheory (Pt LocalInertiaGroup WeilDeligneRep₂ ptV)
open MainClauses.ArithmeticGeometry.AbelianModularity (motivic Belongs)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open MainClauses.AbelianCuspForms (Place Pair)
open AutomorphicTensorProduct (CF)
open scoped Classical

namespace NumberFieldES.Conductor

local instance : IsGalois ℚ Qb := IsGalois.mk

variable {x : Pt} {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {q p g : ℕ}

def NoInversion (q g : ℕ) : Prop :=
  ∀ n : ℕ, 2 < n → n ∣ q + 1 → ¬ n.totient ∣ 2 * g

theorem noInversion_of_primes (h4 : ¬ 4 ∣ q + 1)
    (hr : ∀ r : ℕ, r.Prime → Odd r → r ∣ q + 1 → ¬ r - 1 ∣ 2 * g) :
    NoInversion q g := by
  intro n hn hd ht
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hn with h | ⟨r, hP, hD, ho⟩
  · exact h4 (h.trans hd)
  · apply hr r hP ho (hD.trans hd)
    rw [← Nat.totient_prime hP]
    exact (Nat.totient_dvd_of_dvd hD).trans ht

theorem noInversion_of_rational (hq : q % 12 = 1) : NoInversion q 1 := by
  intro n hn hd ht
  rcases GoodReduction.rational_orders (by simpa using ht) with h|h|h|h|h <;> subst n <;> omega

abbrev matInertia (U : WeilDeligneRep₂ x.k x.P ℂ 2) :=
  (U.ρ.comp (Subgroup.inclusion (in_weil_group x))).toHomUnits

theorem matInertia_finite (U : WeilDeligneRep₂ x.k x.P ℂ 2) :
    Finite (matInertia (x := x) U).range := by
  obtain ⟨N, hN, ht⟩ := U.smooth
  have hi : (Gal N).FiniteIndex := ⟨by
    rw [CharactersWithLocalConditions.Gal, ← N.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'⟩
  let f := matInertia (x := x) U
  have hk : f.ker.FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (J x))
    intro z hz
    apply Units.ext
    exact ht _ z.property hz
  exact Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange f).surjective

theorem inertia_totient (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (z : (ptV k v).W) (hz : z.val ∈ J (ptV k v)) :
    (orderOf (U.ρ z)).totient ∣ 2 * Module.finrank ℚ P.E := by
  obtain ⟨ex, loc, _⟩ := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k
  let _ : NumberField P.E := (ex.form P).1
  let f := matInertia (x := ptV k v) U
  have : Finite f.range := matInertia_finite (x := ptV k v) U
  let ρ : f.range →* Matrix (Fin 2) (Fin 2) ℂ := (Units.coeHom _).comp f.range.subtype
  have hi : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hdet (y : f.range) : (ρ y).det = 1 := by
    obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective y
    exact hd _ w.property
  let y := f.rangeRestrict ⟨z.val, hz⟩
  obtain ⟨ζ, hζ, hτ⟩ := Block.primitive_trace ρ hi hdet y
  have hpos := orderOf_pos y
  have hi' : IsIntegral P.E (ρ y).trace := by
    rw [hτ]
    exact ((hζ.isIntegral hpos).add (hζ.inv.isIntegral hpos)).tower_top
  have hfix : ∀ σ : ℂ ≃+* ℂ, (∀ a : P.E, σ (a : ℂ) = (a : ℂ)) →
      σ (ρ y).trace = (ρ y).trace :=
    self_conjugate_trace Results.words.1.2.2.2.1.classes hP (((loc P π hP).1 v).2) hrk U hr z
  obtain ⟨t, ht⟩ := descent_trace P.E (ρ y).trace hi' hfix
  change (orderOf (ρ y)).totient ∣ _
  rw [orderOf_injective ρ hi]
  exact GoodReduction.totient_dvd_twice_degree hpos.ne' hζ (ht.trans hτ)

theorem square_of_inversion (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (z : (ptV k v).W) (hz : z.val ∈ J (ptV k v)) (hpow : (U.ρ z) ^ (q+1) = 1)
    (hex : NoInversion q (Module.finrank ℚ P.E)) : (U.ρ z)^2 = 1 := by
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf (U.ρ z) ≤ 2 := le_of_not_gt fun h =>
    hex _ h hdvd (inertia_totient hP hrk U hr hd z hz)
  have hpos : 0 < orderOf (U.ρ z) := Nat.pos_of_dvd_of_pos hdvd (by omega)
  rw [← orderOf_dvd_iff_pow_eq_one]
  rcases (show orderOf (U.ρ z) = 1 ∨ orderOf (U.ρ z) = 2 by omega) with h|h <;> simp [h]

theorem fixed_of_inversion (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (z : (ptV k v).W) (hz : z.val ∈ J (ptV k v)) (hpow : (U.ρ z) ^ (q+1) = 1)
    (hex : NoInversion q (Module.finrank ℚ P.E)) : (U.ρ z)^q = U.ρ z := by
  have hs := square_of_inversion hP hrk U hr hd z hz hpow hex
  rw [pow_succ] at hpow
  rw [pow_two] at hs
  calc
    _ = (U.ρ z)^q * (U.ρ z * U.ρ z) := by rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, hpow, one_mul]

end NumberFieldES.Conductor
end
