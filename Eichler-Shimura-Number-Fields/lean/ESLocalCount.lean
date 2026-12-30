import ESLocalDvd
/-! A power kills a valuation precisely when its exponent divides the
corresponding principal fractional ideal count. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace NumberFieldES.Wang
open NumberField IsDedekindDomain
open WeilDeligneTheory (principalIdele₄)
open NumberFieldES.GoodReduction (Place)
open scoped nonZeroDivisors WithZero

variable {K : Type} [Field K] [NumberField K]

theorem local_dvd_iff (v : Place K) (u : Kˣ) (N : ℕ) :
    (N : ℤ) ∣ FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K)) ↔
      ∃ b : (v.adicCompletion K)ˣ,
        eval v (principalIdele₄ K u) * b^N ∈ localUnits v := by
  refine ⟨?_, fun ⟨b,hb⟩ => local_dvd v u N b hb⟩
  rintro ⟨m, hm⟩
  obtain ⟨x,hx⟩ := v.valuation_surjective K (WithZero.exp m)
  have hx0 : x ≠ 0 := fun h => WithZero.exp_ne_zero (a := m) (by rw [← hx,h,map_zero])
  let b := eval v (principalIdele₄ K (Units.mk0 x hx0))
  have hb : Valued.v b.val = WithZero.exp m :=
    (eval_principal_valuation v (Units.mk0 x hx0)).trans hx
  have hu : v.valuation K (u : K) ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  refine ⟨b, (localUnits_iff_valuation v _).mpr ?_⟩
  rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    eval_principal_valuation, hb, ← WithZero.exp_log hu, log_valuation_principal, hm,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, neg_add_cancel, WithZero.exp_zero]

theorem finiteClasses_iff_count (S : Finset (Place K)) (N : ℕ) :
    FiniteClasses S N ↔
      ∃ T : Finset Kˣ, ∀ u : Kˣ,
        (∀ v ∉ S, (N : ℤ) ∣ FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K))) →
        ∃ t ∈ T, ∃ y : Kˣ, u = t * y ^ N := by
  simp only [FiniteClasses, local_dvd_iff]

end NumberFieldES.Wang
#print axioms NumberFieldES.Wang.local_dvd_iff
#print axioms NumberFieldES.Wang.finiteClasses_iff_count
