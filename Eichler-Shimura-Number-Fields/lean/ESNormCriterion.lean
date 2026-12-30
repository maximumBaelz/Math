import Numerical03
import ESWeilRamification
import ESReversing

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Gal Qb IsFrob Zb)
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


/-- Tame noncommutative branch. Frobenius interchanges the eigenspaces,
so its trace is zero and the full order of inertia divides q + 1. -/
theorem tame_dichotomy {Γ : Type} [Group Γ] [Finite Γ]
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℂ)
    (hi : Function.Injective ρ) (hd : ∀ y, (ρ y).det = 1)
    (htot : ∀ y : Γ, (orderOf y).totient ∣ 2 * g)
    (hp : p.Prime) (hnd : ¬ p - 1 ∣ 2 * g)
    (W : Subgroup Γ) [W.Normal] (hw : IsPGroup p W) [IsCyclic (Γ ⧸ W)]
    (φ : MulAut Γ) (B : Matrix (Fin 2) (Fin 2) ℂ) (hb : IsUnit B)
    (hφ : ∀ y, B * ρ y = ρ (φ y) * B)
    (htame : ∀ y, QuotientGroup.mk' W (φ y) = (QuotientGroup.mk' W y) ^ q) :

    IsCyclic Γ ∧ ((∀ y, Commute B (ρ y)) ∨
      B.trace = 0 ∧ 2 < Nat.card Γ ∧ Nat.card Γ ∣ q + 1 ∧ (Nat.card Γ).totient ∣ 2 * g) := by
  have hnp (y : Γ) := GoodReduction.prime_not_dvd_inertia hp (htot y) hnd
  have hinj : Function.Injective (QuotientGroup.mk' W) := by
    apply (injective_iff_map_eq_one _).mpr
    intro y hy
    have hmem : y ∈ W := by rw [← QuotientGroup.eq_one_iff]; exact hy
    obtain ⟨a, ha⟩ := hw ⟨y, hmem⟩
    have ht : y ^ p ^ a = 1 := congrArg W.subtype ha
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((hp.coprime_iff_not_dvd.mpr (hnp y)).pow_left a)
        (orderOf_dvd_of_pow_eq_one ht) (dvd_refl _))
  have hc : IsCyclic Γ := isCyclic_of_injective _ hinj
  have hact (y : Γ) : φ y = y ^ q := hinj ((htame y).trans (map_pow _ _ _).symm)

  refine ⟨hc, ?_⟩
  by_cases hfix : ∀ y, φ y = y
  · exact Or.inl fun y => (hφ y).trans (by rw [hfix])
  right
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  have hmove : φ y ≠ y := by
    intro he
    apply hfix
    intro z
    rw [hact]
    by_cases hq : 1 ≤ q
    · have hyq : orderOf y ∣ q - 1 := by
        apply orderOf_dvd_of_pow_eq_one
        rw [pow_sub _ hq, pow_one, ← hact, he, mul_inv_cancel]
      have hzq := (orderOf_dvd_natCard z).trans (hy ▸ hyq : Nat.card Γ ∣ q - 1)
      have hz := orderOf_dvd_iff_pow_eq_one.mp hzq
      exact (show z ^ q = z ^ (q-1) * z by rw [← pow_succ, Nat.sub_add_cancel hq]).trans (by rw [hz, one_mul])
    · have hq0 : q = 0 := by omega
      rw [hact, hq0, pow_zero] at he
      rw [← he, orderOf_one] at hy
      have hu := orderOf_dvd_natCard z
      rw [← hy] at hu
      rw [orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hu), one_pow]
  have hm : Commute (φ y) y := by rw [hact]; exact (Commute.refl y).pow_left q
  have hinv := (ESWild.eq_or_inv_of_commute_of_trace_eq ρ hi hd hm
    (ESFrobenius.trace_of_intertwining hb (hφ y))).resolve_left hmove
  have hs := Block.reverse_difference ρ y B ((hφ y).trans (by rw [hinv]))
  have hz : ρ y - ρ (y⁻¹) ≠ 0 := fun h => hmove (hinv.trans (hi (sub_eq_zero.mp h)).symm)
  have htr := (Linear.swapping_square _ _ hb hz hs _ _ (Block.quadratic B)).1
  rw [← hy]
  refine ⟨htr, ?_, ?_, htot y⟩
  · by_contra! h
    have := orderOf_pos y
    have ht : orderOf y ∣ 2 := by
      rcases (show orderOf y = 1 ∨ orderOf y = 2 by omega) with h|h <;> simp [h]
    exact hmove (hinv.trans (inv_eq_of_mul_eq_one_right (by rw [← pow_two, ← orderOf_dvd_iff_pow_eq_one]; exact ht)))
  · apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, ← hact, hinv, inv_mul_cancel]

theorem noInversion_square_prime (hp : p.Prime) (h5 : 5 ≤ p) : NoInversion (p ^ 2) 1 := by
  apply noInversion_of_rational
  have h2 := hp.odd_of_ne_two (by omega)
  have h3 : ¬ 3 ∣ p := fun hd => (hp.eq_one_or_self_of_dvd 3 hd).elim (by omega) (by omega)
  rw [pow_two, Nat.mul_mod]
  obtain ⟨z, hz⟩ := h2
  have hm : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hm with h|h|h|h <;> rw [h]


theorem numerical_action {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) :
    HasWeilAction (ptV k v) U p := by
  have hq : (p : 𝓞 Qb) ∈ (ptV k v).P := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 Qb)), ← Ideal.mem_comap]
    change (p : 𝓞 k) ∈ (ptV k v).P.under (𝓞 k)
    have he : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
    rw [he]
    exact hv
  exact fun F hF => Ramification.weil_action (ptV k v) hp hq F hF U

theorem numerical_comm (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (hex : NoInversion (Ideal.absNorm v.asIdeal) (Module.finrank ℚ P.E)) :
    ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a :=
  numerical_comm_of_action hP hrk U hr hd hp hnd hex (numerical_action hp hv U)

/-- In the tame case, a noncommutative Weil image forces the precise
order of the full inertia image to divide q+1 and every arithmetic
Frobenius to have zero trace. -/
theorem tame_alternative (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F) :
    let Γ := (matInertia (x := ptV k v) U).range
    IsCyclic Γ ∧ ((∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a) ∨
      (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)).trace = 0 ∧
      2 < Nat.card Γ ∧ Nat.card Γ ∣ Ideal.absNorm v.asIdeal + 1 ∧
      (Nat.card Γ).totient ∣ 2 * Module.finrank ℚ P.E) := by
  let f := matInertia (x := ptV k v) U
  let ρ : f.range →* Matrix (Fin 2) (Fin 2) ℂ := (Units.coeHom _).comp f.range.subtype
  have hi : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hdet (y : f.range) : (ρ y).det = 1 := by
    obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective y
    exact hd _ w.property
  have htot (y : f.range) : (orderOf y).totient ∣ 2 * Module.finrank ℚ P.E := by
    rw [← orderOf_injective ρ hi]
    obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective y
    exact inertia_totient hP hrk U hr hd (Subgroup.inclusion (in_weil_group _) w) w.property
  obtain ⟨hf, hb, φ, W, hw, hW, hc, htame, hφ⟩ := numerical_action hp hv U F hF
  obtain ⟨hcyc, hcase⟩ :=
    tame_dichotomy ρ hi hdet htot hp hnd W hW φ _ hb hφ htame
  refine ⟨hcyc, hcase.imp_left ?_⟩
  intro hcomm
  exact Ramification.weil_commute (ptV k v) F hF U hcyc (fun y => (hcomm y).eq)

theorem tame_inertia_cyclic (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E) :
    IsCyclic (matInertia (x := ptV k v) U).range := by
  obtain ⟨F, hF⟩ := frobenius_from_gln (ptV k v)
  exact (tame_alternative hP hrk U hr hd hp hv hnd F hF).1

theorem tame_nonzero_trace (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F)
    (htr : (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)).trace ≠ 0) :
    ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a :=
  (tame_alternative hP hrk U hr hd hp hv hnd F hF).2.resolve_right fun h => htr h.1

/-- In particular, this applies to rational coefficient fields at inert
primes of a quadratic field, outside residue characteristics two and three. -/
theorem rational_norm_square (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal)
    (h5 : 5 ≤ p) (he : Module.finrank ℚ P.E = 1) (hQ : Ideal.absNorm v.asIdeal = p ^ 2) :
    ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a := by
  refine numerical_comm hP hrk U hr hd hp hv ?_ ?_
  · rw [he]
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2 * 1) h
    omega
  · rw [he, hQ]
    exact noInversion_square_prime hp h5

#print axioms tame_dichotomy
#print axioms noInversion_square_prime
#print axioms numerical_comm
#print axioms tame_alternative
#print axioms rational_norm_square
end NumberFieldES.Conductor
end
