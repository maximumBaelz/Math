import ESNormPair

/-!
# Simultaneous norm identities at all obstruction primes congruent to three

The parameter m is one at 2 and at primes congruent to three modulo
four. At the other primes one chooses any obstruction prime m. Whenever
there is none the comparison will have an empty range of applications.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NumberFieldES.Block
variable {n p f m : ℕ}

private theorem neg_of_div (h : n ∣ p^f+1) : (p : ZMod n)^f = -1 := by
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at he
  exact eq_neg_of_add_eq_zero_left he

theorem odd_exponent (hn : n.Prime) (hn3 : n % 4 = 3) (hd : n ∣ p^f+1) :
    Odd f ∧ ¬ IsSquare (p : ZMod n) := by
  let : Fact n.Prime := ⟨hn⟩
  have hns : ¬ IsSquare ((p : ZMod n)^f) := by
    rw [neg_of_div hd, FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not.mpr hn3
  refine ⟨?_, fun h => hns (h.pow _)⟩
  rcases Nat.even_or_odd f with ⟨k,rfl⟩ | ho
  · exact (hns ⟨(p : ZMod n)^k, pow_add _ _ _⟩).elim
  · exact ho

private theorem minus_square (hd : n ∣ p^f+1) (ho : Odd f) :
    IsSquare (-(p : ZMod n)) := by
  obtain ⟨k,rfl⟩ := ho
  refine ⟨(p : ZMod n)^(k+1), ?_⟩
  rw [← pow_add,show k+1+(k+1)=2*k+1+1 by omega,pow_succ,neg_of_div hd,neg_one_mul]

private theorem distinct_primes (hp : p.Prime) (hn : n.Prime) (hn3 : n % 4 = 3)
    (hd : n ∣ p^f+1) : ¬ p ∣ n := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq hp hn).mp h
  have hh := (odd_exponent hn hn3 hd).2
  rw [← he,ZMod.natCast_self] at hh
  exact hh IsSquare.zero

/-- Conditions on the first parameter of the rational symbol (−m,−p). -/
def NormIndex (p f m : ℕ) : Prop :=
  ((p = 2 ∨ p % 4 = 3) ∧ m = 1) ∨
  (p % 4 = 1 ∧ m.Prime ∧ m % 4 = 3 ∧ m ∣ p^f+1)

theorem NormIndex.pos (hi : NormIndex p f m) : 0 < m := by
  rcases hi with ⟨_,rfl⟩ | ⟨_,h,_⟩
  · exact Nat.one_pos
  · exact h.pos

private theorem nonresidue (hp : p.Prime) (hp1 : p % 4 = 1) (hn : n.Prime)
    (hn3 : n % 4 = 3) (hd : n ∣ p^f+1) : ¬IsSquare (n : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact n.Prime := ⟨hn⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := n) hp1 (by omega)]
  exact (odd_exponent hn hn3 hd).2

private theorem square_binary (z : ZMod 2) : IsSquare z :=
  ⟨z, (by decide : ∀ x : ZMod 2, x = x*x) z⟩

theorem NormIndex.represent (hi : NormIndex p f m) (hp : p.Prime)
    (hn : n.Prime) (hn3 : n % 4 = 3) (hd : n ∣ p^f+1) :
    ∃ x y : ℚ, x^2 + p*y^2 = (n : ℚ)*m := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact n.Prime := ⟨hn⟩
  have hpn := distinct_primes hp hn hn3 hd
  have ho := odd_exponent hn hn3 hd
  rcases hi with ⟨hpm,rfl⟩ | ⟨hp1,hm,hm3,hdm⟩
  · rw [Nat.cast_one,mul_one]
    apply rational_norm_of_squares hp hn.pos hpn (minus_square hd ho.1)
    rcases hpm with rfl | hp3
    · exact square_binary _
    · exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hn3
        (fun e => hpn (e ▸ dvd_refl _))).mpr ho.2
  · by_cases hmn : m = n
    · subst m
      exact ⟨n,0,by ring⟩
    have hpm := distinct_primes hp hm hm3 hdm
    have hcop : ¬p ∣ n*m := fun h => (hp.dvd_mul.mp h).elim hpn hpm
    have hd' := (hn.coprime_iff_not_dvd.mpr (fun e =>
      hmn ((Nat.prime_dvd_prime_iff_eq hn hm).mp e).symm)).mul_dvd_of_dvd_of_dvd hd hdm
    rw [← Nat.cast_mul]
    apply rational_norm_of_squares hp (Nat.mul_pos hn.pos hm.pos) hcop (minus_square hd' ho.1)
    have h₁ := quadraticChar_neg_one_iff_not_isSquare.mpr (nonresidue hp hp1 hn hn3 hd)
    have h₂ := quadraticChar_neg_one_iff_not_isSquare.mpr (nonresidue hp hp1 hm hm3 hdm)
    rw [← quadraticChar_one_iff_isSquare (show ((n*m : ℕ) : ZMod p) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact hcop),Nat.cast_mul,map_mul,h₁,h₂]
    norm_num

end NumberFieldES.Block
#print axioms NumberFieldES.Block.NormIndex.represent
