import Mathlib

/-!
# The level (175) over the Bianchi field of discriminant −7

The calculations concern the field, ramification and level only.
Existence of the Bianchi form and surface is a separate arithmetic result.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace NumberFieldES.BianchiLevel

open NumberField Polynomial

/-- Ramification, the unique prime above 7, and the square level.
The proof works for any presentation of the quadratic field. -/
theorem square_level {K : Type*} [Field K] [NumberField K] (hdeg : Module.finrank ℚ K = 2)
    {a : K} (ha : a ^ 2 = -7) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ Ideal.absNorm P = 7 ∧
      (7 : 𝓞 K) ∈ P ∧ (∀ Q : Ideal (𝓞 K), Q.IsPrime → (7 : 𝓞 K) ∈ Q → Q = P) ∧
      Ideal.span {(7 : 𝓞 K)} = P ^ 2 ∧
      Ideal.span {(175 : 𝓞 K)} = (Ideal.span {(5 : 𝓞 K)} * P) ^ 2 := by
  have hi : IsIntegral ℤ a := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [ha]
    simpa using (isIntegral_natCast (R := ℤ) (B := K) 7).neg
  let b : 𝓞 K := ⟨a, hi⟩
  have hb : b ^ 2 = -7 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K (b ^ 2) = algebraMap (𝓞 K) K (-7)
    rw [map_pow, map_neg, map_ofNat]
    exact ha
  let P := Ideal.span {b}
  have hs : P ^ 2 = Ideal.span {(7 : 𝓞 K)} := by
    rw [show P = Ideal.span {b} from rfl, Ideal.span_singleton_pow, hb, Ideal.span_singleton_neg]
  have hn : Ideal.absNorm P = 7 := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    change Ideal.absNorm P ^ 2 = 7 ^ 2
    rw [← map_pow, hs]
    simpa [RingOfIntegers.rank, hdeg] using
      (Ideal.absNorm_span_natCast (S := 𝓞 K) 7)
  have hp : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm
    ((Nat.irreducible_iff_nat_prime _).mpr (hn.symm ▸ Nat.prime_seven))
  have hm := hp.isMaximal (show P ≠ ⊥ by
    intro hz
    rw [hz] at hn
    simp at hn)
  refine ⟨P, hm, hn, ?_, ?_, hs.symm, ?_⟩
  · have hx := P.pow_mem_of_mem (Ideal.mem_span_singleton_self b) 2 (by decide)
    rw [hb] at hx
    simpa using P.neg_mem hx
  · intro Q hQ h7
    apply Eq.symm
    apply hm.eq_of_le hQ.ne_top
    apply Q.span_singleton_le_iff_mem.mpr
    rw [← hQ.pow_mem_iff_mem 2 (by decide), hb]
    exact Q.neg_mem h7
  · rw [mul_pow, hs, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    norm_num

/-- A presentation of ℚ(√−7). -/
def relation : ℚ[X] := X ^ 2 - C (-7)

instance : Fact (Irreducible relation) := by
  constructor
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [relation]
  · intro x hx
    simp [IsRoot, relation] at hx
    nlinarith [sq_nonneg x]

abbrev BianchiField := AdjoinRoot relation

theorem degree : Module.finrank ℚ BianchiField = 2 := by
  have hne := (inferInstance : Fact (Irreducible relation)).out.ne_zero
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

instance : NumberField BianchiField := by
  let _ : CharZero BianchiField := Algebra.charZero_of_charZero ℚ BianchiField
  let _ : FiniteDimensional ℚ BianchiField :=
    Module.finite_of_finrank_pos (by rw [degree]; decide)
  exact ⟨⟩

theorem root_square : AdjoinRoot.root relation ^ 2 = -7 := by
  have h : eval₂ (AdjoinRoot.of relation) (AdjoinRoot.root relation)
      (X ^ 2 - C (-7) : ℚ[X]) = 0 := AdjoinRoot.eval₂_root relation
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_neg, map_ofNat, sub_eq_zero] at h
  exact h

/-- The ideal relation in the example following Corollary 5. -/
theorem bianchi_level :
    ∃ P : Ideal (𝓞 BianchiField), P.IsMaximal ∧ Ideal.absNorm P = 7 ∧
      (7 : 𝓞 BianchiField) ∈ P ∧
      (∀ Q : Ideal (𝓞 BianchiField), Q.IsPrime → (7 : 𝓞 BianchiField) ∈ Q → Q = P) ∧
      Ideal.span {(7 : 𝓞 BianchiField)} = P ^ 2 ∧
      Ideal.span {(175 : 𝓞 BianchiField)} = (Ideal.span {(5 : 𝓞 BianchiField)} * P) ^ 2 :=
  square_level degree root_square

end NumberFieldES.BianchiLevel

#print axioms NumberFieldES.BianchiLevel.square_level
#print axioms NumberFieldES.BianchiLevel.degree
#print axioms NumberFieldES.BianchiLevel.root_square
#print axioms NumberFieldES.BianchiLevel.bianchi_level