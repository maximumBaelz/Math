import Mathlib

/-!
# Quadratic Gauss sums in the trace field

Write the two evaluations of the Gauss sum simultaneously in the basis
1,ζ. Subtraction and addition isolate its anti-invariant and invariant
parts respectively. This gives explicit square identities in the centre.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace NumberFieldES.Block
variable {p : ℕ} {E Ω : Type} [Field E] [Field Ω] [CharZero Ω] [Algebra E Ω]
    {ζ : Ω} {t : E}

omit [CharZero Ω] in
private theorem affine_powers (hζ : ζ ≠ 0) (ht : algebraMap E Ω t = ζ + ζ⁻¹) (n : ℕ) :
    ∃ a b : E, ζ^n = algebraMap E Ω a + algebraMap E Ω b * ζ ∧
      (ζ⁻¹)^n = algebraMap E Ω a + algebraMap E Ω b * ζ⁻¹ := by
  induction n with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,h,g⟩ := ih
    refine ⟨-b,a+b*t,?_,?_⟩
    · rw [pow_succ, h, map_neg, map_add, map_mul, ht]
      field_simp
      ring
    · rw [pow_succ, g, map_neg, map_add, map_mul, ht]
      field_simp
      ring

omit [CharZero Ω] in
private theorem gauss_coordinates [Fact p.Prime] (hζ : IsPrimitiveRoot ζ p)
    (ht : algebraMap E Ω t = ζ + ζ⁻¹) (χ : MulChar (ZMod p) ℤ) :
    let ψ := AddChar.zmodChar p hζ.pow_eq_one
    let χ' := χ.ringHomComp (Int.castRingHom Ω)
    ∃ a b : E, gaussSum χ' ψ = algebraMap E Ω a + algebraMap E Ω b * ζ ∧
      gaussSum χ' ψ⁻¹ = algebraMap E Ω a + algebraMap E Ω b * ζ⁻¹ := by
  have hz := hζ.ne_zero (NeZero.ne _)
  choose a b ha hb using affine_powers hz ht
  refine ⟨∑ i, (χ i : E) * a i.val, ∑ i, (χ i : E) * b i.val, ?_, ?_⟩
  · simp only [gaussSum, MulChar.ringHomComp_apply, Int.coe_castRingHom,
      AddChar.zmodChar_apply, map_sum, map_mul, map_intCast, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ha]
    ring
  · simp only [gaussSum, MulChar.ringHomComp_apply, Int.coe_castRingHom, AddChar.inv_apply',
      AddChar.zmodChar_apply, ← inv_pow, map_sum, map_mul, map_intCast, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hb]
    ring

private theorem gauss_identity [Fact p.Prime] (hp : p ≠ 2)
    (hζ : IsPrimitiveRoot ζ p) (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    let ε : Ω := (quadraticChar (ZMod p) (-1) : ℤ)
    ∃ (G : Ω) (a b : E), G^2 = ε*p ∧ G = algebraMap E Ω a + algebraMap E Ω b * ζ ∧
      ε*G = algebraMap E Ω a + algebraMap E Ω b * ζ⁻¹ := by
  let χ := quadraticChar (ZMod p)
  let χ' := χ.ringHomComp (Int.castRingHom Ω)
  let ψ := AddChar.zmodChar p hζ.pow_eq_one
  have hp' : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hχ : χ' ≠ 1 := (MulChar.ringHomComp_ne_one_iff
    (show Function.Injective (Int.castRingHom Ω) from Int.cast_injective)).mpr (quadraticChar_ne_one hp')
  have hχ' : χ'.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root _ hζ
  obtain ⟨a,b,ha,hb⟩ := gauss_coordinates hζ ht χ
  refine ⟨gaussSum χ' ψ,a,b,?_,ha,?_⟩
  · have h := gaussSum_sq hχ hχ' hψ
    rw [ZMod.card] at h
    exact h
  · have h := gaussSum_mulShift_eq χ' ψ (-1 : (ZMod p)ˣ)
    rw [hχ'.inv, Units.val_neg, Units.val_one, ← AddChar.inv_mulShift] at h
    exact h.symm.trans hb

theorem gauss_discriminant (hp : p.Prime) (hm : p % 4 = 3)
    (hζ : IsPrimitiveRoot ζ p) (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    ∃ s : E, (t^2 - 4) * s^2 = -(p : E) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr hm
  obtain ⟨G,a,b,hG,ha,hb⟩ := gauss_identity (by omega : p ≠ 2) hζ ht
  rw [hs, Int.cast_neg, Int.cast_one, neg_one_mul] at hG hb
  have hdiff : (ζ - ζ⁻¹) * algebraMap E Ω (b / 2) = G := by
    rw [map_div₀, map_ofNat]
    linear_combination hb / 2 - ha / 2
  have hdisc : (ζ + ζ⁻¹)^2 - 4 = (ζ - ζ⁻¹)^2 := by
    have hz := hζ.ne_zero hp.ne_zero
    field_simp
    ring
  refine ⟨b / 2, (algebraMap E Ω).injective ?_⟩
  rw [map_mul, map_sub, map_pow, map_ofNat, ht, hdisc, map_pow, ← mul_pow, hdiff, map_neg,
    map_natCast, hG]

theorem gauss_real_root (hp : p.Prime) (hm : p % 4 = 1)
    (hζ : IsPrimitiveRoot ζ p) (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    ∃ s : E, s^2 = (p : E) := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero), FiniteField.isSquare_neg_one_iff,
      ZMod.card]
    omega
  obtain ⟨G,a,b,hG,ha,hb⟩ := gauss_identity (by omega : p ≠ 2) hζ ht
  rw [hs, Int.cast_one, one_mul] at hG hb
  have hsum : algebraMap E Ω (a + b*t/2) = G := by
    rw [map_add, map_div₀, map_mul, map_ofNat, ht]
    linear_combination -hb / 2 - ha / 2
  exact ⟨a + b*t/2, (algebraMap E Ω).injective (by rw [map_pow, hsum, map_natCast, hG])⟩

end NumberFieldES.Block
#print axioms NumberFieldES.Block.gauss_discriminant
#print axioms NumberFieldES.Block.gauss_real_root
