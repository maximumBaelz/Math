import Thue01
import ESFibre

/-!
# Rational presentations of the quaternion needed in orders three and four

The witnesses are two orthogonal pure quaternions. Their squares determine
the entire algebra. The construction works before extension to the centre.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Module
open scoped TensorProduct
namespace NumberFieldES.Block

/-- A presentation using pure orthogonal vectors in the symbol (a,b). -/
def PurePair (a b A B : ℚ) : Prop :=
  ∃ x y z u v w : ℚ, a*x^2 + b*y^2 - a*b*z^2 = A ∧ a*u^2 + b*v^2 - a*b*w^2 = B ∧
    a*x*u + b*y*v - a*b*z*w = 0

variable {a b A B : ℚ}

theorem PurePair.multiplier (h : PurePair a b A B) (s : ℚ) : PurePair a b A (B*s^2) := by
  obtain ⟨x,y,z,u,v,w,hx,hy,hz⟩ := h
  exact ⟨x,y,z,u*s,v*s,w*s,hx, by rw [← hy]; ring, by linear_combination s * hz⟩

theorem PurePair.equiv (h : PurePair a b A B) (hA : A ≠ 0) (hB : B ≠ 0) :
    Nonempty (QuaternionAlgebra ℚ A 0 B ≃ₐ[ℚ] QuaternionAlgebra ℚ a 0 b) := by
  obtain ⟨x,y,z,u,v,w,hx,hy,hz⟩ := h
  let i : QuaternionAlgebra ℚ a 0 b := ⟨0,x,y,z⟩
  let j : QuaternionAlgebra ℚ a 0 b := ⟨0,u,v,w⟩
  let q : QuaternionAlgebra.Basis (QuaternionAlgebra ℚ a 0 b) A 0 B :=
    { i := i
      j := j
      k := i*j
      i_mul_i := by
        ext <;> simp [i] <;> first | ring1 | linear_combination hx
      j_mul_j := by
        ext <;> simp [j] <;> first | ring1 | linear_combination hy
      i_mul_j := rfl
      j_mul_i := by
        ext <;> simp [i,j] <;> first | ring1 | linear_combination 2 * hz }
  have hi := faithful_quaternion q hA hB
  have hdim : finrank ℚ (QuaternionAlgebra ℚ A 0 B) =
      finrank ℚ (QuaternionAlgebra ℚ a 0 b) := by
    rw [QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four]
  have hs : Function.Surjective q.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := q.liftHom.toLinearMap)).mp hi
  exact ⟨AlgEquiv.ofBijective q.liftHom ⟨hi,hs⟩⟩

theorem PurePair.base_change {E : Type} [Field E] [CharZero E] {a' b' : E}
    (h : PurePair a b A B) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (he : algebraMap ℚ E A = a') (he' : algebraMap ℚ E B = b') :
    Nonempty (E ⊗[ℚ] symbolCSA a b ha hb ≃ₐ[E] symbolCSA a' b' ha' hb') := by
  have hA : A ≠ 0 := fun hz => ha' (by rw [← he, hz, map_zero])
  have hB : B ≠ 0 := fun hz => hb' (by rw [← he', hz, map_zero])
  obtain ⟨e⟩ := h.equiv hA hB
  let e' : symbolCSA a b ha hb ≃ₐ[ℚ] symbolCSA A B hA hB := e.symm
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e').trans
    (changeSymbol hA hB ha' hb' he he')⟩

variable {p f : ℕ}

theorem PurePair.odd_power (h : PurePair a b A (-(p : ℚ))) (hf : Odd f) :
    PurePair a b A (-((p^f : ℕ) : ℚ)) := by
  obtain ⟨k,rfl⟩ := hf
  rw [Nat.cast_pow, pow_succ, pow_mul', mul_comm, ← neg_mul]
  exact h.multiplier _

theorem PurePair.power (h₁ : PurePair a b A (-1)) (hp : PurePair a b A (-(p : ℚ)))
    (f : ℕ) : PurePair a b A (-((p^f : ℕ) : ℚ)) := by
  rcases Nat.even_or_odd f with he | ho
  · obtain ⟨k,rfl⟩ := he
    rw [Nat.cast_pow, pow_add, ← sq, ← one_mul (((p : ℚ)^k)^2), ← neg_mul]
    exact h₁.multiplier _
  · exact hp.odd_power ho

/-- The presentation used in the proof may be chosen freely when the
orders three and four do not yield an obstruction. -/
def RationalModel (p : ℕ) (a b : ℚ) : Prop :=
  (p = 2 → a = -1 ∧ b = -1) ∧
  (p = 3 → a = -3 ∧ b = -1) ∧
  (3 < p → p % 4 = 3 → a = -1 ∧ b = -(p : ℚ)) ∧
  (3 < p → p % 4 ≠ 3 → p % 3 = 2 → a = -3 ∧ b = -(p : ℚ))

private theorem odd_of_inverse {m : ℕ} (hsmall : m = 3 ∨ m = 4) (hd : m ∣ p^f + 1) :
    p % m = m - 1 ∧ Odd f := by
  have : NeZero m := ⟨by omega⟩
  have he : (p : ZMod m)^f = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h
    exact eq_neg_of_add_eq_zero_left h
  have hs : ∀ x : ZMod m, x^2 = 0 ∨ x^2 = 1 := by
    rcases hsmall with rfl | rfl <;> decide
  have hne : (1 : ZMod m) ≠ -1 := by rcases hsmall with rfl | rfl <;> decide
  have hu : (p : ZMod m)^2 = 1 := by
    rcases hs p with hz | ho
    · have hf : f ≠ 0 := fun h => hne (by simpa [h] using he)
      have hpow := congrArg (fun a : ZMod m => a^2) he
      rw [← pow_mul, mul_comm, pow_mul, hz, zero_pow hf, neg_sq, one_pow] at hpow
      have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
      exact (zero_ne_one hpow).elim
    · exact ho
  rcases Nat.even_or_odd f with hf | hf
  · obtain ⟨k,rfl⟩ := hf
    rw [← two_mul, pow_mul, hu, one_pow] at he
    exact (hne he).elim
  · refine ⟨?_, hf⟩
    obtain ⟨k,rfl⟩ := hf
    rw [pow_succ, pow_mul, hu, one_pow, one_mul] at he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast] at h
    rcases hsmall with rfl | rfl <;> exact h

private theorem model_three_at_large (hp : p.Prime) (h : RationalModel p a b)
    (hp' : 3 < p) (h3 : p % 3 = 2) : PurePair a b (-3) (-(p : ℚ)) := by
  by_cases h4 : p % 4 = 3
  · obtain ⟨rfl,rfl⟩ := h.2.2.1 hp' h4
    obtain ⟨x,y,hn⟩ := norm_three hp h3 h4
    have hn' : (x : ℚ)^2 + p = 3 * (y : ℚ)^2 := by exact_mod_cast hn
    have hy : (y : ℚ) ≠ 0 := by
      intro hy
      rw [hy] at hn'
      have hpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
      nlinarith
    refine ⟨(x : ℚ)/y, 0, 1/(y : ℚ), 0, 1, 0, ?_, by ring, by ring⟩
    field_simp
    linear_combination -hn'
  · obtain ⟨rfl,rfl⟩ := h.2.2.2 hp' h4 h3
    exact ⟨1,0,0,0,1,0,by ring,by ring,by ring⟩

variable {c : ℕ}

theorem RationalModel.three (h : RationalModel p a b) (hp : p.Prime)
    (hc : (c = 1 ∧ p ∣ 3) ∨ (c = p ^ f ∧ (p ∣ 3 ∨ 3 ∣ p ^ f + 1))) :
    PurePair a b (-3) (-(c : ℚ)) := by
  by_cases h3 : p = 3
  · obtain ⟨rfl,rfl⟩ := h.2.1 h3
    subst p
    have h₁ : PurePair (-3) (-1) (-3) (-1) := ⟨1,0,0,0,1,0,by norm_num,by norm_num,by norm_num⟩
    rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simpa using h₁
    · exact h₁.power ⟨1,0,0,0,0,1,by norm_num,by norm_num,by norm_num⟩ f
  have hnd : ¬ p ∣ 3 := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  obtain ⟨rfl,hd⟩ := hc.resolve_left (fun hh => hnd hh.2)
  obtain ⟨hp3,hf⟩ := odd_of_inverse (.inl rfl) (hd.resolve_left hnd)
  apply PurePair.odd_power _ hf
  by_cases h2 : p = 2
  · obtain ⟨rfl,rfl⟩ := h.1 h2
    subst p
    exact ⟨1,1,1,1,-1,0,by norm_num,by norm_num,by norm_num⟩
  · exact model_three_at_large hp h (by have := hp.two_le; omega) hp3

theorem RationalModel.four (h : RationalModel p a b) (hp : p.Prime)
    (hc : (c = 1 ∧ p ∣ 4) ∨ (c = p ^ f ∧ (p ∣ 4 ∨ 4 ∣ p ^ f + 1))) :
    PurePair a b (-4) (-(c : ℚ)) := by
  by_cases h2 : p = 2
  · obtain ⟨rfl,rfl⟩ := h.1 h2
    subst p
    have h₁ : PurePair (-1) (-1) (-4) (-1) := ⟨2,0,0,0,1,0,by norm_num,by norm_num,by norm_num⟩
    rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simpa using h₁
    · exact h₁.power ⟨2,0,0,0,1,1,by norm_num,by norm_num,by norm_num⟩ f
  have hnd : ¬ p ∣ 4 := fun hd =>
    h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (by exact hd : p ∣ 2^2)))
  obtain ⟨rfl,hd⟩ := hc.resolve_left (fun hh => hnd hh.2)
  obtain ⟨hp4,hf⟩ := odd_of_inverse (.inr rfl) (hd.resolve_left hnd)
  apply PurePair.odd_power _ hf
  by_cases h3 : p = 3
  · obtain ⟨rfl,rfl⟩ := h.2.1 h3
    subst p
    exact ⟨0,2,0,1,0,0,by norm_num,by norm_num,by norm_num⟩
  · obtain ⟨rfl,rfl⟩ := h.2.2.1 (by have := hp.two_le; omega) hp4
    exact ⟨2,0,0,0,1,0,by norm_num,by ring,by ring⟩

end NumberFieldES.Block

#print axioms NumberFieldES.Block.PurePair.base_change
#print axioms NumberFieldES.Block.RationalModel.three
#print axioms NumberFieldES.Block.RationalModel.four
