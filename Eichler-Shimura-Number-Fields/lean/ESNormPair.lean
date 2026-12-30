import Mathlib

/-!
# Rational norms from two modular square tests

Choose two distinct triples in a box with the same two linear residues.
The form x²+p y²−n z² on their difference is a multiple of pn strictly
between −pn and 2pn. In either case division of two norms represents n.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NumberFieldES.Block
variable {n p : ℕ}

private theorem diff_le_sqrt (n : ℕ) (i j : Fin (n.sqrt + 1)) :
    ((i.val : ℤ) - j.val)^2 ≤ n := by
  have h1 : ((i.val : ℤ) - j.val) ≤ n.sqrt := by omega
  have h2 : -((n.sqrt : ℤ)) ≤ i.val - (j.val : ℤ) := by omega
  have h3 : (n.sqrt : ℤ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private theorem diff_lt_sqrt (hn : ¬IsSquare n) (i j : Fin (n.sqrt + 1)) :
    ((i.val : ℤ) - j.val)^2 < n := by
  apply lt_of_le_of_ne (diff_le_sqrt n i j)
  exact fun he => hn (Int.isSquare_natCast_iff.mp ⟨_, by rw [← sq]; exact he.symm⟩)

private theorem nonsquare_prod (hp : p.Prime) (hcop : ¬ p ∣ n) : ¬IsSquare (n*p) := by
  rintro ⟨x,hx⟩
  have h : p ∣ x := hp.dvd_of_dvd_pow (show p ∣ x^2 by rw [sq, ← hx]; exact dvd_mul_left p n)
  obtain ⟨a,rfl⟩ := h
  apply hcop
  refine ⟨a*a, Nat.mul_right_cancel hp.pos ?_⟩
  rw [hx]
  ring

private theorem norm_ratio {x y z k : ℤ} (hp : 0 < p)
    (hn : x^2 + (p : ℤ)*y^2 = n*(z^2 + (p : ℤ)*k^2))
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ a b : ℚ, a^2 + p*b^2 = n := by
  have heq : (x : ℚ)^2 + (p : ℚ)*y^2 = (n : ℚ)*((z : ℚ)^2 + (p : ℚ)*k^2) := by
    exact_mod_cast hn
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hd : (z : ℚ)^2 + (p : ℚ)*k^2 ≠ 0 := by
    intro hd
    rw [hd,mul_zero] at heq
    rcases hne with hx | hy | hz
    · have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx
      exact (ne_of_gt (by positivity)) heq
    · have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
      exact (ne_of_gt (by positivity)) heq
    · have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz
      exact (ne_of_gt (by positivity)) hd
  let d : ℚ := (z : ℚ)^2 + (p : ℚ)*k^2
  refine ⟨((x : ℚ)*z + (p : ℚ)*y*k)/d, ((y : ℚ)*z - (x : ℚ)*k)/d, ?_⟩
  dsimp [d]
  field_simp
  linear_combination ((z : ℚ)^2+(p : ℚ)*k^2)*heq

theorem rational_norm_of_squares (hp : p.Prime) (hn : 0 < n) (hcop : ¬p ∣ n)
    (hr : IsSquare (-(p : ZMod n))) (hs : IsSquare (n : ZMod p)) :
    ∃ a b : ℚ, a^2 + p*b^2 = n := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨s,hs⟩ := hs
  let : NeZero n := ⟨hn.ne'⟩
  let : Fact p.Prime := ⟨hp⟩
  let A := Fin ((n*p).sqrt + 1) × Fin (n.sqrt + 1) × Fin (p.sqrt + 1)
  let f : A → ZMod n × ZMod p :=
    fun t => (t.1.val - r*t.2.1.val, t.1.val - s*t.2.2.val)
  have hcard : Fintype.card (ZMod n × ZMod p) < Fintype.card A := by
    simp only [A,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    apply Nat.mul_self_lt_mul_self_iff.mp
    conv_rhs => rw [← sq, mul_pow, mul_pow]
    have hnp := Nat.lt_succ_sqrt' (n*p)
    have hn' := Nat.lt_succ_sqrt' n
    have hp' := Nat.lt_succ_sqrt' p
    exact Nat.mul_lt_mul_of_lt_of_lt hnp (Nat.mul_lt_mul_of_lt_of_lt hn' hp')
  obtain ⟨i,j,hij,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := i.1.val - (j.1.val : ℤ)
  let y : ℤ := i.2.1.val - (j.2.1.val : ℤ)
  let z : ℤ := i.2.2.val - (j.2.2.val : ℤ)
  have hx : x^2 < (n : ℤ)*p := by
    rw [← Nat.cast_mul]
    exact diff_lt_sqrt (nonsquare_prod hp hcop) _ _
  have hy : y^2 ≤ n := diff_le_sqrt n _ _
  have hz : z^2 < p := diff_lt_sqrt hp.prime.not_isSquare _ _
  have h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra! he
    dsimp [x,y,z] at he
    apply hij
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have h1 : (x : ZMod n) = r * y := by
    simp only [x,y, Int.cast_sub, Int.cast_natCast]
    have h' := congrArg Prod.fst hf
    dsimp [f] at h'
    linear_combination h'
  have h2 : (x : ZMod p) = s * z := by
    simp only [x,z, Int.cast_sub, Int.cast_natCast]
    have h' := congrArg Prod.snd hf
    dsimp [f] at h'
    linear_combination h'
  have nd : (n : ℤ) ∣ x^2 + p*y^2 - n*z^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [h1,ZMod.natCast_self]
    linear_combination - (y : ZMod n)^2 * hr
  have pd : (p : ℤ) ∣ x^2 + p*y^2 - n*z^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [h2,hs,ZMod.natCast_self]
    ring
  have hd := (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hcop).symm).mul_dvd nd pd
  obtain ⟨k,hk⟩ := hd
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hku : k < 2 := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_left hy hp'.le,
      mul_le_mul_of_nonneg_left hh (mul_pos hn' hp').le, mul_nonneg hn'.le (sq_nonneg z)]
  have hkl : -1 < k := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left hz hn', mul_nonneg hp'.le (sq_nonneg y),sq_nonneg x,
      mul_le_mul_of_nonneg_left hh (mul_pos hn' hp').le]
  apply norm_ratio (n := n) (k := k) hp.pos _ h
  have hsq : k^2 = k := by interval_cases k <;> norm_num
  rw [hsq]
  linear_combination hk

end NumberFieldES.Block
#print axioms NumberFieldES.Block.rational_norm_of_squares
