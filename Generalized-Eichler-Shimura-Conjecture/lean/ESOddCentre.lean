import Gauss01
import ESNormIndex
import RatC02

/-!
# Explicit quaternion comparison for every centre of odd degree

All possible odd obstruction primes n are three modulo four. The Gauss
sum changes the first parameter to −n. A single rational symbol (−m,−p)
then suffices for all n, using the rational norm identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Module
open scoped TensorProduct
namespace NumberFieldES.Block

variable {n m p f c : ℕ} {E Ω : Type} [Field E] [NumberField E]
    [Field Ω] [CharZero Ω] [Algebra E Ω]

private theorem scale_first {a d b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (s : E) (he : d*s^2 = a) :
    Nonempty (symbolCSA a b ha hb ≃ₐ[E] symbolCSA d b hd hb) := by
  let q : QuaternionAlgebra.Basis (QuaternionAlgebra E d 0 b) a 0 b :=
    { i := ⟨0,s,0,0⟩
      j := ⟨0,0,1,0⟩
      k := ⟨0,0,0,s⟩
      i_mul_i := by
        ext <;> simp
        linear_combination he
      j_mul_j := by ext <;> simp
      i_mul_j := by ext <;> simp
      j_mul_i := by ext <;> simp }
  have hi := faithful_quaternion q ha hb
  have heq : finrank E (QuaternionAlgebra E a 0 b) = finrank E (QuaternionAlgebra E d 0 b) := by
    rw [QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four]
  have hs : Function.Surjective q.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
      (f := q.liftHom.toLinearMap)).mp hi
  exact ⟨AlgEquiv.ofBijective q.liftHom ⟨hi,hs⟩⟩

def normQuaternion (p m : ℕ) (hp : p.Prime) (hm : 0 < m) : CSA.{0,0} ℚ :=
  symbolCSA (-(m : ℚ)) (-(p : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne'))
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))

theorem normQuaternion_division (hp : p.Prime) (hm : 0 < m)
    (x : normQuaternion p m hp hm) (hx : x ≠ 0) : ∃ y, y*x = 1 :=
  negative_symbol_division (neg_lt_zero.mpr (Nat.cast_pos.mpr hm))
    (neg_lt_zero.mpr (Nat.cast_pos.mpr hp.pos)) x hx

private theorem pair_prime (hi : NormIndex p f m) (hp : p.Prime)
    (hn : n.Prime) (hn3 : n % 4 = 3)
    (hc : (c = 1 ∧ p ∣ n) ∨ (c = p^f ∧ (p ∣ n ∨ n ∣ p^f+1))) :
    PurePair (-(m : ℚ)) (-(p : ℚ)) (-(n : ℚ)) (-(c : ℚ)) := by
  by_cases he : p = n
  · subst n
    have hm : m = 1 := hi.elim And.right (fun h => by have := h.1; omega)
    subst m
    have h₁ : PurePair (-((1 : ℕ) : ℚ)) (-(p : ℚ)) (-(p : ℚ)) (-1) :=
      ⟨0,1,0,1,0,0,by ring,by ring,by ring⟩
    rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simpa using h₁
    · exact h₁.power ⟨0,1,0,0,0,1,by ring,by ring,by ring⟩ f
  have hnd : ¬ p ∣ n := fun h => he ((Nat.prime_dvd_prime_iff_eq hp hn).mp h)
  obtain ⟨rfl,hh⟩ := hc.resolve_left (fun h => hnd h.2)
  have hd := hh.resolve_left hnd
  obtain ⟨x,y,hxy⟩ := hi.represent hp hn hn3 hd
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi.pos.ne'
  apply PurePair.odd_power _ (odd_exponent hn hn3 hd).1
  refine ⟨x/m,0,y/m,0,1,0,?_,by ring,by ring⟩
  field_simp
  linear_combination -hxy

private theorem four_condition (hp : p.Prime) (h2 : p ≠ 2) (hd : 4 ∣ p^f + 1) :
    p % 4 = 3 ∧ Odd f := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h
  have he := eq_neg_of_add_eq_zero_left h
  have hk := hp.eq_two_or_odd.resolve_left h2
  have hm : p % 4 = 3 := by
    by_contra hh
    have h1 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod,show p%4=1 by omega]; norm_num
    rw [h1,one_pow] at he
    exact (by decide : (1 : ZMod 4) ≠ -1) he
  have hm' : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod,hm]; decide
  rw [hm'] at he
  refine ⟨hm, ?_⟩
  rcases Nat.even_or_odd f with h | h
  · rw [h.neg_one_pow] at he
    exact ((by decide : (1 : ZMod 4) ≠ -1) he).elim
  · exact h

private theorem pair_four (hi : NormIndex p f m) (hp : p.Prime)
    (hc : (c = 1 ∧ p ∣ 4) ∨ (c = p^f ∧ (p ∣ 4 ∨ 4 ∣ p^f+1))) :
    PurePair (-(m : ℚ)) (-(p : ℚ)) (-4) (-(c : ℚ)) := by
  by_cases h2 : p = 2
  · subst p
    have hm : m = 1 := hi.elim And.right (fun h => by have := h.1; omega)
    subst m
    have h₁ : PurePair (-((1 : ℕ) : ℚ)) (-((2 : ℕ) : ℚ)) (-4) (-1) :=
      ⟨2,0,0,0,1/2,1/2,by norm_num,by norm_num,by norm_num⟩
    rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · simpa using h₁
    · exact h₁.power ⟨2,0,0,0,1,0,by norm_num,by norm_num,by norm_num⟩ f
  have hnd : ¬p ∣ 4 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)))
  obtain ⟨rfl,hh⟩ := hc.resolve_left (fun h => hnd h.2)
  obtain ⟨hp3,ho⟩ := four_condition hp h2 (hh.resolve_left hnd)
  have hm : m = 1 := hi.elim And.right (fun h => by have := h.1; omega)
  subst m
  exact PurePair.odd_power ⟨2,0,0,0,1,0,by norm_num,by ring,by ring⟩ ho

theorem NormIndex.isomorphism (hi : NormIndex p f m) (hp : p.Prime)
    (hs : (n.Prime ∧ n % 4 = 3) ∨ n = 4)
    (hc : (c = 1 ∧ p ∣ n) ∨ (c = p^f ∧ (p ∣ n ∨ n ∣ p^f+1)))
    {t : E} {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) (ht : algebraMap E Ω t = ζ + ζ⁻¹)
    (ha : t^2 - 4 ≠ 0) (hb : -(c : E) ≠ 0) :
    Nonempty (E ⊗[ℚ] normQuaternion p m hp hi.pos ≃ₐ[E]
      symbolCSA (t^2 - 4) (-(c : E)) ha hb) := by
  have hA : -(m : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hi.pos.ne')
  have hB : -(p : ℚ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hc' : algebraMap ℚ E (-(c : ℚ)) = -(c : E) := by rw [map_neg,map_natCast]
  rcases hs with ⟨hn,h3⟩ | rfl
  · obtain ⟨s,he⟩ := gauss_discriminant hn h3 hζ ht
    have hn' : -(n : E) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne_zero)
    obtain ⟨e⟩ := (pair_prime hi hp hn h3 hc).base_change hA hB hn' hb
      (by rw [map_neg,map_natCast]) hc'
    obtain ⟨g⟩ := scale_first hn' hb ha s he
    exact ⟨e.trans g⟩
  · have hs : ζ^2 = -1 := (sq_eq_one_iff.mp
      (show (ζ^2)^2 = 1 by rw [← pow_mul]; exact hζ.pow_eq_one)).resolve_left
      (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    have ht0 : t = 0 := by
      apply (algebraMap E Ω).injective
      rw [ht,map_zero]
      apply mul_right_cancel₀ (hζ.ne_zero (by decide))
      rw [add_mul,inv_mul_cancel₀ (hζ.ne_zero (by decide))]
      linear_combination hs
    exact (pair_four hi hp hc).base_change hA hB ha hb (by rw [ht0]; norm_num) hc'

omit [CharZero Ω] in
private theorem prime_trace_mod_four (hE : Odd (finrank ℚ E)) (hn : n.Prime) (hn' : 2 < n)
    {t : E} {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    n % 4 = 3 := by
  have h := GoodReduction.totient_dvd_twice_degree hn.ne_zero hζ ht
  rw [Nat.totient_prime hn] at h
  have hk := hn.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨d,hd⟩ := hE
  by_contra hh
  have := dvd_trans (by omega : 4 ∣ n-1) h
  omega

theorem NormIndex.comparison (hi : NormIndex p f m) (hp : p.Prime)
    (hE : Odd (finrank ℚ E)) : Comparison E Ω (normQuaternion p m hp hi.pos) p f := by
  intro n c t ζ hn hshape hc hζ ht ha hb
  have hs := hshape.imp_left fun h => And.intro h (prime_trace_mod_four hE h hn hζ ht)
  exact ⟨_, hi.isomorphism hp hs hc hζ ht ha hb, IsBrauerEquivalent.refl _⟩


omit [CharZero Ω] in
/-- Either there is a suitable common index, or all possible obstruction
orders are excluded by congruences, independently of the symbol. -/
theorem odd_comparison_free (hp : p.Prime) (hE : Odd (finrank ℚ E))
    (h : ¬ ∃ m : ℕ, NormIndex p f m) (H : CSA.{0,0} ℚ) : Comparison E Ω H p f := by
  have hp1 : p % 4 = 1 := by
    have he : ¬(p = 2 ∨ p % 4 = 3) := fun he => h ⟨1,Or.inl ⟨he,rfl⟩⟩
    have := hp.eq_two_or_odd
    omega
  intro n c t ζ hn hshape hc hζ ht _ _
  exfalso
  rcases hshape with hpr | rfl
  · have hn3 := prime_trace_mod_four hE hpr hn hζ ht
    have hnd : ¬p ∣ n := fun hh => by
      have := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hh
      omega
    have hd := (hc.resolve_left (fun h => hnd h.2)).2.resolve_left hnd
    exact h ⟨n, Or.inr ⟨hp1,hpr,hn3,hd⟩⟩
  · have hnd : ¬p ∣ 4 := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd))
      omega
    have hd := (hc.resolve_left (fun h => hnd h.2)).2.resolve_left hnd
    have := (four_condition hp (by omega) hd).1
    omega

open scoped Classical in
/-- Choose the explicit symbol. In the unobstructed case we may take the
quaternion provided by the Tate realization without any coordinates. -/
def oddModel (p f : ℕ) (hp : p.Prime) (H : CSA.{0,0} ℚ) : CSA.{0,0} ℚ :=
  if h : ∃ m, NormIndex p f m then normQuaternion _ _ hp h.choose_spec.pos else H

theorem oddModel_comparison (hp : p.Prime) (hE : Odd (finrank ℚ E)) (H : CSA.{0,0} ℚ) :
    Comparison E Ω (oddModel p f hp H) p f := by
  unfold oddModel
  split
  · rename_i h
    exact h.choose_spec.comparison hp hE
  · rename_i h
    exact odd_comparison_free hp hE h H


theorem oddModel_eq (hp : p.Prime) (h3 : p = 2 ∨ p % 4 = 3) (H : CSA.{0,0} ℚ) :
    oddModel p f hp H = normQuaternion p 1 hp Nat.one_pos := by
  have he : ∃ m, NormIndex p f m := ⟨1,Or.inl ⟨h3,rfl⟩⟩
  have hm : he.choose = 1 := he.choose_spec.elim And.right (fun h => by have := h.1; omega)
  rw [oddModel, dite_eq_left he]
  congr

theorem oddModel_division (hp : p.Prime) (H : CSA.{0,0} ℚ)
    (hH : ∀ x : H, x ≠ 0 → ∃ y, y*x = 1) :
    ∀ x : oddModel p f hp H, x ≠ 0 → ∃ y, y*x = 1 := by
  by_cases h : ∃ m, NormIndex p f m
  · rw [oddModel,dite_eq_left h]
    exact normQuaternion_division hp h.choose_spec.pos
  · rw [oddModel,dite_eq_right h]
    exact hH

theorem oddModel_rank (hp : p.Prime) (H : CSA.{0,0} ℚ) (hH : finrank ℚ H = 4) :
    finrank ℚ (oddModel p f hp H) = 4 := by
  by_cases h : ∃ m, NormIndex p f m
  · rw [oddModel,dite_eq_left h]
    exact symbol_rank _ _ _ _
  · rw [oddModel,dite_eq_right h]
    exact hH

end NumberFieldES.Block
#print axioms NumberFieldES.Block.oddModel_comparison
#print axioms NumberFieldES.Block.NormIndex.comparison
#print axioms NumberFieldES.Block.normQuaternion_division
