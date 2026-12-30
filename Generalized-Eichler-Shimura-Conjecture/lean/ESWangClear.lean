import ESPowerTests

/-!
# Clearing denominators for the power test

Write d^N u as an integral element A. Only prime divisors of N A
are excluded, so X^N - A has no multiple root modulo any other prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace NumberFieldES.Wang

open NumberField
open NumberFieldES.GoodReduction (Place)
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

theorem clear_small (u : Kˣ) {N : ℕ} (hn : 0 < N) :
    ∃ (S : Finset (Place K)) (d A : 𝓞 K),
      (algebraMap (𝓞 K) K d) ^ N * u.val = algebraMap (𝓞 K) K A ∧ d ≠ 0 ∧
      ∀ v ∉ S, (N : 𝓞 K) ∉ v.asIdeal ∧ A ∉ v.asIdeal := by
  classical
  let q := IsLocalization.sec (𝓞 K)⁰ u.val
  let d : 𝓞 K := q.2.val
  let A : 𝓞 K := d ^ (N - 1) * q.1
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero q.2.property
  have ha : q.1 ≠ 0 := IsLocalization.sec_fst_ne_zero u.ne_zero
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) ha
  have hN : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hI : (Ideal.span {(N : 𝓞 K) * A} : Ideal (𝓞 K)) ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero hN hA)
  let U := Ideal.finite_factors hI
  refine ⟨U.toFinset,d,A,?_,hd,?_⟩
  · have hs : algebraMap (𝓞 K) K q.1 = algebraMap (𝓞 K) K d * u.val :=
      IsLocalization.sec_spec' (𝓞 K)⁰ u.val
    unfold A
    rw [map_mul,map_pow,hs,← mul_assoc,← pow_succ,Nat.sub_add_cancel hn]
  · intro v hv
    have hu : (N : 𝓞 K) * A ∉ v.asIdeal := by
      intro h
      exact hv (U.mem_toFinset.mpr (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h)))
    exact ⟨fun h => hu (v.asIdeal.mul_mem_right A h),
      fun h => hu (v.asIdeal.mul_mem_left _ h)⟩

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.clear_small