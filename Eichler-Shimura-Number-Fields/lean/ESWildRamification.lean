import Mathlib

/-!
# The first ramification group acts with p-power order

For an endomorphism congruent to the identity modulo the square of a
proper ideal, the difference from the identity raises the filtration by
one. The Krull intersection theorem then rules out prime-to-p order.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace NumberFieldES.Ramification

variable {R : Type*} [CommRing R] (I : Ideal R) (σ : R →+* R)

theorem increases (h : ∀ z, σ z - z ∈ I ^ 2) {n : ℕ} {z : R} (hz : z ∈ I ^ n) :
    σ z - z ∈ I ^ (n + 1) := by
  induction n generalizing z with
  | zero => exact Ideal.pow_le_pow_right (by decide : 0 + 1 ≤ 2) (h z)
  | succ n ih =>
    rw [pow_succ'] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have hs : σ a ∈ I := by
        have he : σ a - a ∈ I := by
          simpa using (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) (h a))
        simpa using I.add_mem he ha
      have he : σ (a * b) - a * b = (σ a - a) * b + σ a * (σ b - b) := by
        rw [map_mul]
        ring
      rw [he]
      apply Ideal.add_mem
      · rw [show n.succ + 1 = 2 + n by omega, pow_add]
        exact Ideal.mul_mem_mul (h a) hb
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hs (ih hb)
    · intro a b ha hb
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

theorem iterate_difference (h : ∀ z, σ z - z ∈ I ^ 2)
    {n : ℕ} {z : R} (hz : σ z - z ∈ I ^ n) (m : ℕ) :
    σ^[m] z - z - (m : R) * (σ z - z) ∈ I ^ (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : σ^[m] z - z ∈ I ^ n := by
      have h₁ := Ideal.pow_le_pow_right (Nat.le_succ n) ih
      simpa using (I ^ n).add_mem h₁ ((I ^ n).mul_mem_left (m : R) hz)
    have hu := increases I σ h hd
    rw [map_sub] at hu
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    convert (I ^ (n + 1)).add_mem hu ih using 1
    ring

theorem fixes_of_coprime [IsNoetherianRing R] [IsDomain R] (hI : I ≠ ⊤)
    (h : ∀ z, σ z - z ∈ I ^ 2) {p m : ℕ} (hp : (p : R) ∈ I)
    (hm : p.Coprime m) (ht : ∀ z : R, σ^[m] z = z) (z : R) : σ z = z := by
  obtain ⟨u, v, huv⟩ := hm.cast (R := R)
  apply sub_eq_zero.mp
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain I hI, Ideal.mem_iInf]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have ht' := iterate_difference I σ h ih m
    rw [ht, sub_self, zero_sub, Ideal.neg_mem_iff] at ht'
    have hp' : (p : R) * (σ z - z) ∈ I ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hp ih
    rw [← one_mul (σ z - z), ← huv, add_mul, mul_assoc, mul_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ u hp') (Ideal.mul_mem_left _ v ht')

theorem power_congruent (h : ∀ z, σ z - z ∈ I ^ 2) (r : ℕ) (z : R) :
    σ^[r] z - z ∈ I ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    simpa using (I ^ 2).add_mem (h (σ^[r] z)) ih

/-- A finite-order element of the first ramification group has p-power order. -/
theorem power_of_prime [IsNoetherianRing R] [IsDomain R] (hI : I ≠ ⊤)
    (h : ∀ z, σ z - z ∈ I ^ 2) {p m : ℕ} (hp : p.Prime) (hP : (p : R) ∈ I)
    (hm : 0 < m) (ht : ∀ z : R, σ^[m] z = z) :
    ∃ e : ℕ, ∀ z : R, σ^[p ^ e] z = z := by
  let d := p ^ m.factorization p
  have hd : ∀ z, (σ ^ d) z - z ∈ I ^ 2 := by
    rw [RingHom.coe_pow]
    exact power_congruent I σ h d
  refine ⟨m.factorization p, ?_⟩
  have hv := fixes_of_coprime I (σ ^ d) hI hd hP (Nat.coprime_ordCompl hp hm.ne')
  have he : ∀ z, (σ ^ d)^[m / d] z = z := by
    rw [RingHom.coe_pow, ← Function.iterate_mul, show d * (m / d) = m from
      Nat.ordProj_mul_ordCompl_eq_self m p]
    exact ht
  specialize hv he
  rw [RingHom.coe_pow] at hv
  exact hv

open NumberField

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (N : IntermediateField ℚ Ω) (g : Gal(Ω/ℚ))

/-- The normalizer of a fixing subgroup preserves the intermediate field. -/
theorem stable [IsGalois ℚ Ω] (hg : ∀ u ∈ N.fixingSubgroup, g⁻¹ * u * g ∈ N.fixingSubgroup)
    (a : Ω) (ha : a ∈ N) : g a ∈ N := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup N,
    IntermediateField.mem_fixedField_iff]
  intro u hu
  have h := (N.mem_fixingSubgroup_iff _).mp (hg u hu) a ha
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
  exact (g.apply_symm_apply (u (g a))).symm.trans (congrArg g h)

/-- Restrict a field automorphism to the ring of integers of a stable field. -/
theorem restrict_integers (hg : ∀ a ∈ N, g a ∈ N) :
    ∃ σ : 𝓞 N →+* 𝓞 N, ∀ z : 𝓞 N, ((σ z).val : Ω) = g (z.val : Ω) := by
  let τ : N →+* N := g.toRingHom.restrict N N hg
  let b : 𝓞 N →+* N := τ.comp (algebraMap (𝓞 N) N)
  have hi (z : 𝓞 N) : IsIntegral ℤ (b z) := IsIntegral.map τ.toIntAlgHom z.property
  exact ⟨b.codRestrict (integralClosure ℤ N) hi, fun _ => rfl⟩

theorem fixes_integers_iff [NumberField N] {σ : 𝓞 N →+* 𝓞 N}
    (hσ : ∀ z : 𝓞 N, ((σ z).val : Ω) = g (z.val : Ω)) (r : ℕ) :
    (∀ z, σ^[r] z = z) ↔ g ^ r ∈ N.fixingSubgroup := by
  have he (z : 𝓞 N) : ((σ^[r] z).val : Ω) = (g ^ r) (z.val : Ω) := by
    rw [AlgEquiv.coe_pow]
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', hσ, ih, Function.iterate_succ_apply']
  rw [N.mem_fixingSubgroup_iff]
  constructor
  · intro h a ha
    have heq : (g ^ r).toRingHom.comp (algebraMap N Ω) = algebraMap N Ω := by
      apply IsFractionRing.ringHom_ext (A := 𝓞 N)
      intro z
      exact (he z).symm.trans (by rw [h]; rfl)
    exact DFunLike.congr_fun heq ⟨a, ha⟩
  · intro h z
    apply RingOfIntegers.ext
    apply Subtype.ext
    exact (he z).trans (h _ z.val.property)

theorem absolute_galois : IsGalois ℚ (AlgebraicClosure ℚ) := by infer_instance

end NumberFieldES.Ramification

#print axioms NumberFieldES.Ramification.fixes_of_coprime
#print axioms NumberFieldES.Ramification.power_congruent
#print axioms NumberFieldES.Ramification.power_of_prime
#print axioms NumberFieldES.Ramification.stable
#print axioms NumberFieldES.Ramification.restrict_integers
#print axioms NumberFieldES.Ramification.fixes_integers_iff
#print axioms NumberFieldES.Ramification.absolute_galois