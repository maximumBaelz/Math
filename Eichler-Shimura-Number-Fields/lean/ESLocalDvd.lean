import ESPowerTests

/-!
# Local unit cancellation and exponents of principal fractional ideals

The valuation of the principal idèle at v comes from the global valuation.
The logarithm of this multiplicative valuation has the opposite sign from
the exponent in the principal fractional ideal. Cancelling by an N-th power
therefore gives an integral multiple of N, also for negative exponents.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace NumberFieldES.Wang
open NumberField IsDedekindDomain
open WeilDeligneTheory (principalIdele₄)
open NumberFieldES.GoodReduction (Place)
open scoped nonZeroDivisors WithZero

theorem log_valuation_principal {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (v : HeightOneSpectrum R) (u : Fˣ) :
    WithZero.log (v.valuation F (u : F)) =
      -FractionalIdeal.count F v (FractionalIdeal.spanSingleton R⁰ (u : F)) := by
  let d := IsLocalization.sec R⁰ (u : F)
  have hd : algebraMap R F (d.2 : R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R F) d.2.property
  have hI : FractionalIdeal.spanSingleton R⁰ (u : F) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr u.ne_zero
  have he : FractionalIdeal.spanSingleton R⁰ (u : F) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R F (d.2 : R))⁻¹ *
        ↑(Ideal.span {d.1} : Ideal R) := by
    rw [FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [show algebraMap R F d.1 = algebraMap R F (d.2 : R) * u from
      IsLocalization.sec_spec' R⁰ _, inv_mul_cancel_left₀ hd]
  rw [FractionalIdeal.count_well_defined F v hI he, ← v.valuationOfNeZeroToFun_eq]
  change (-(Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {d.1})).factors : ℤ) -
    (-(Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(d.2 : R)})).factors : ℤ) = _
  abel

variable {K : Type} [Field K] [NumberField K]

theorem localUnits_iff_valuation (v : Place K) (a : (v.adicCompletion K)ˣ) :
    a ∈ localUnits v ↔ Valued.v a.val = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one

theorem eval_principal_valuation (v : Place K) (u : Kˣ) :
    Valued.v (eval v (principalIdele₄ K u)).val = v.valuation K (u : K) :=
  v.valuedAdicCompletion_eq_valuation' (u : K)

theorem local_dvd (v : Place K) (u : Kˣ) (N : ℕ) (b : (v.adicCompletion K)ˣ)
    (h : eval v (principalIdele₄ K u) * b ^ N ∈ localUnits v) :
    (N : ℤ) ∣ FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K)) := by
  have hv := (localUnits_iff_valuation v _).mp h
  rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, eval_principal_valuation] at hv
  have hu : v.valuation K (u : K) ≠ 0 := (map_ne_zero _).mpr u.ne_zero
  have hb : Valued.v b.val ≠ 0 := (map_ne_zero _).mpr b.ne_zero
  have hl := congrArg WithZero.log hv
  rw [WithZero.log_mul hu (pow_ne_zero _ hb), WithZero.log_pow, WithZero.log_one,
    log_valuation_principal, nsmul_eq_mul] at hl
  exact ⟨WithZero.log (Valued.v b.val), by linear_combination -hl⟩


theorem local_dvd_outside {S : Finset (Place K)} {u : Kˣ} {N : ℕ}
    (h : ∀ v ∉ S, ∃ b : (v.adicCompletion K)ˣ,
      eval v (principalIdele₄ K u) * b ^ N ∈ localUnits v) :
    ∀ v ∉ S, (N : ℤ) ∣ FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K)) := by
  intro v hv
  obtain ⟨b,hb⟩ := h v hv
  exact local_dvd v u N b hb

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.log_valuation_principal
#print axioms NumberFieldES.Wang.local_dvd
