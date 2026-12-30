import ESArithmeticFrobenius
import ESCyclic

/-! Reduction of prime-to-residue roots of unity and the exact period
of arithmetic Frobenius on a primitive root of order q^n-1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open NumberField
namespace NumberFieldES.GoodReduction

private theorem reduce_root {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    (f : A →+* B) {n : ℕ} (hn : (n : B) ≠ 0) {x : A} (hx : IsPrimitiveRoot x n) :
    IsPrimitiveRoot (f x) n := by
  refine ⟨by rw [← map_pow,hx.pow_eq_one,map_one],?_⟩
  intro m hm
  apply hx.dvd_of_pow_eq_one
  by_contra h
  have e : (∑ i ∈ Finset.range n, (x^m)^i) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
    rw [geom_sum_mul,← pow_mul,mul_comm m n,pow_mul,hx.pow_eq_one,one_pow,sub_self]
  apply hn
  replace e := congrArg f e
  simpa [map_sum,map_pow,hm] using e

private theorem pow_period {R : Type} [CommRing R] [IsDomain R]
    {x : R} {q n m : ℕ} (hq : 1 < q) (hn : 0 < n)
    (hx : IsPrimitiveRoot x (q^n-1)) (hm : x^(q^m) = x) : n ∣ m := by
  have hxn : 1 < q^n := one_lt_pow₀ hq hn.ne'
  have hfix : x^(q^n) = x := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ q^n from hxn.le),pow_succ,hx.pow_eq_one,one_mul]
  have all (a : ℕ) : x^(q^(n*a)) = x := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,hfix]
  have hrest : x^(q^(m%n)) = x := by
    conv_lhs at hm => rw [← Nat.mod_add_div m n,Nat.add_comm,pow_add,pow_mul,all]
    exact hm
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have hq' : 1 < q^(m%n) := one_lt_pow₀ hq h
  have notzero : x ≠ 0 := (hx.isUnit (by omega)).ne_zero
  have hdiv : q^n - 1 ∣ q^(m%n) - 1 := by
    apply hx.dvd_of_pow_eq_one
    apply mul_right_cancel₀ notzero
    rw [← pow_succ,Nat.sub_add_cancel hq'.le,hrest,one_mul]
  have hl := Nat.le_of_dvd (show 0 < q^(m%n) - 1 by omega) hdiv
  have hu : q^(m%n) < q^n := Nat.pow_lt_pow_right hq (Nat.mod_lt m hn)
  omega

variable {K : Type} [Field K] [NumberField K] {v : Place K} {P : PrimeAbove v}

theorem residue_detector (P : PrimeAbove v) {n : ℕ} (hn : 0 < n) :
    ∃ x : 𝓞 (AlgebraicClosure K), ∀ m : ℕ, x^(v.asIdeal.absNorm^m) - x ∈ P.val → n ∣ m := by
  let Ω := AlgebraicClosure K
  let q := v.asIdeal.absNorm
  let t := q^n-1
  have hq : 1 < q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have ht : 0 < t := Nat.sub_pos_of_lt (one_lt_pow₀ hq hn.ne')
  let _ : NeZero t := ⟨ht.ne'⟩
  have hmax : P.val.IsMaximal := P.property.1
  have hov : P.val.LiesOver v.asIdeal := P.property.2
  let f := Ideal.Quotient.mk P.val
  have hq0 : (q : 𝓞 Ω ⧸ P.val) = 0 := by
    rw [← map_natCast f,Ideal.Quotient.eq_zero_iff_mem]
    have hu := v.asIdeal.absNorm_mem
    change (q : 𝓞 K) ∈ v.asIdeal at hu
    rw [Ideal.over_def P.val v.asIdeal] at hu
    change algebraMap (𝓞 K) (𝓞 Ω) (q : 𝓞 K) ∈ P.val at hu
    rwa [map_natCast] at hu
  have ht0 : (t : 𝓞 Ω ⧸ P.val) ≠ 0 := by
    have eq : t+1 = q^n := Nat.sub_add_cancel (Nat.one_le_pow n q (by omega))
    intro h
    apply one_ne_zero (α := 𝓞 Ω ⧸ P.val)
    simpa [h,hq0,hn.ne'] using congrArg (fun j : ℕ => (j : 𝓞 Ω ⧸ P.val)) eq
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω t
  let x : 𝓞 Ω := hξ.toInteger
  have hx : IsPrimitiveRoot x t := hξ.toInteger_isPrimitiveRoot
  refine ⟨x,fun m hm => pow_period (x := f x) hq hn (reduce_root f ht0 hx) ?_⟩
  exact sub_eq_zero.mp (by rw [← map_pow,← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.residue_detector
