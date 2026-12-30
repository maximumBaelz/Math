import Mathlib

/-!
# A norm identity at primes congruent to eleven modulo twelve

Quadratic reciprocity gives a square root of three modulo p.
Two pairs of small residues have equal image, so their differences
represent a multiple of p by the form x² − 3y². Bounds and the residue
modulo three force that multiple to be −p.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NumberFieldES.Block
variable {p : ℕ}

private theorem prime_sqrt_bound (hp : p.Prime)
    (i j : Fin (p.sqrt + 1)) : ((i.val : ℤ) - j.val)^2 < p := by
  have hle : p.sqrt * p.sqrt ≤ p := Nat.sqrt_le _
  have hlt : p.sqrt * p.sqrt < p := lt_of_le_of_ne hle fun h =>
    hp.prime.not_isSquare ⟨_, h.symm⟩
  have h1 : ((i.val : ℤ) - j.val) ≤ p.sqrt := by omega
  have h2 : -((p.sqrt : ℤ)) ≤ i.val - (j.val : ℤ) := by omega
  have h3 : (p.sqrt : ℤ) * p.sqrt < p := by exact_mod_cast hlt
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private theorem nonzero_norm_three (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    x^2 - 3*y^2 ≠ 0 := by
  intro he
  have he' : (x : ℚ)^2 = 3 * (y : ℚ)^2 := by exact_mod_cast sub_eq_zero.mp he
  have hy : y ≠ 0 := by
    intro hy
    rw [hy] at he
    simp at he
    exact h.elim (· he) (· hy)
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hs : IsSquare ((3 : ℕ) : ℚ) := by
    refine ⟨x / (y : ℚ), ?_⟩
    rw [← sq, div_pow, he', mul_div_cancel_right₀ _ (pow_ne_zero _ hy')]
    norm_num
  exact Nat.prime_three.prime.not_isSquare (Rat.isSquare_natCast_iff.mp hs)

private theorem small_multiple (hp : p.Prime) (r : ZMod p) (hr : (3 : ZMod p) = r*r) :
    ∃ x y k : ℤ, x^2 - 3*y^2 = p*k ∧ (k = -1 ∨ k = -2) := by
  let : Fact p.Prime := ⟨hp⟩
  let A := Fin (p.sqrt + 1) × Fin (p.sqrt + 1)
  let f : A → ZMod p := fun t => t.1.val - r * t.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card A := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨i,j,hij,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := i.1.val - (j.1.val : ℤ)
  let y : ℤ := i.2.val - (j.2.val : ℤ)
  have hx : x^2 < p := prime_sqrt_bound hp _ _
  have hy : y^2 < p := prime_sqrt_bound hp _ _
  have h : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! he
    apply hij
    exact Prod.ext (Fin.ext (by dsimp [x] at he; omega)) (Fin.ext (by dsimp [y] at he; omega))
  have hmod : (x : ZMod p) = r * y := by
    simp only [x, y, Int.cast_sub, Int.cast_natCast]
    dsimp [f] at hf
    linear_combination hf
  have hd : (p : ℤ) ∣ x^2 - 3*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hmod, hr]
    ring
  obtain ⟨k,hk⟩ := hd
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hku : k < 0 := by
    by_contra! hh
    have hkn : k ≠ 0 := fun hz => nonzero_norm_three x y h (by rw [hk, hz, mul_zero])
    have : 1 ≤ k := by omega
    nlinarith [sq_nonneg y]
  have hkl : -3 < k := by
    by_contra! hh
    nlinarith [sq_nonneg x]
  exact ⟨x, y, k, hk, by omega⟩

theorem norm_three (hp : p.Prime) (h3 : p % 3 = 2) (h4 : p % 4 = 3) :
    ∃ x y : ℤ, x^2 + p = 3*y^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp3 : (p : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, h3]; norm_num
  have hs : IsSquare (3 : ZMod p) := by
    have h := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
      h4 rfl (by omega)
    rw [hp3] at h
    norm_num only [Nat.cast_ofNat] at h
    exact h.mpr (by rintro ⟨w,hw⟩; exact (by decide : ∀ w : ZMod 3, 2 ≠ w*w) w hw)
  obtain ⟨r,hr⟩ := hs
  obtain ⟨x,y,k,hk,h⟩ := small_multiple hp r hr
  rcases h with rfl | rfl
  · exact ⟨x,y,by linarith⟩
  · have he := congrArg (Int.cast : ℤ → ZMod 3) hk
    push_cast at he
    rw [hp3] at he
    have hzero : (3 : ZMod 3) = 0 := by decide
    rw [hzero, zero_mul, sub_zero] at he
    exact ((by decide : ∀ w : ZMod 3, w^2 ≠ 2 * (-2)) x he).elim

end NumberFieldES.Block

#print axioms NumberFieldES.Block.norm_three
