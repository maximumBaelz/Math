import AOrderRamified
import Mathlib.FieldTheory.Finite.Basic

/-! Local conics for odd primes, including a Hensel lift and the unit case. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
open Polynomial
variable {p a b : ℕ} [hp' : Fact p.Prime]

private theorem norm_lt_one_iff_reduce (z : ℤ_[p]) :
    ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

theorem lift_odd_square (hp : 2 < p) {n : ℕ} (hn : (n : ZMod p) ≠ 0)
    (hs : IsSquare (n : ZMod p)) : ∃ z : ℚ_[p], z^2 = n := by
  obtain ⟨x, hx⟩ := (isSquare_iff_exists_sq _).mp hs
  have hx0 : x ≠ 0 := fun e => hn (by rw [hx, e]; simp)
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  let F : Polynomial ℤ_[p] := X^2 - C (n : ℤ_[p])
  let t : ℤ_[p] := x.val
  have ht : PadicInt.toZMod t = x := by simp [t]
  have he : ‖F.aeval t‖ < 1 := by
    rw [norm_lt_one_iff_reduce]
    simp [F, ht, hx]
  have hd : ‖F.derivative.aeval t‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    apply le_of_not_gt
    rw [norm_lt_one_iff_reduce]
    have he' : F.derivative.aeval t = 2 * t := by norm_num [F]
    rw [he', map_mul, map_ofNat, ht]
    exact mul_ne_zero h2 hx0
  have hl : ‖F.aeval t‖ < ‖F.derivative.aeval t‖ ^ 2 := by simpa only [hd, one_pow] using he
  obtain ⟨z, hz, _⟩ := hensels_lemma hl
  have hz' : z^2 = n := by simpa [F, sub_eq_zero] using hz
  exact ⟨z, by exact_mod_cast congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) hz'⟩

/-- A unit square in the second coefficient supplies a point with x = 0. -/
theorem odd_square (hp : 2 < p) (hb : ¬p ∣ b) (hs : IsSquare (b : ZMod p)) :
    ¬ ConicAnisotropic ℚ_[p] (a:ℚ) (b:ℚ) := by
  intro h
  obtain ⟨z,hz⟩ := lift_odd_square hp (mt (ZMod.natCast_eq_zero_iff _ _).mp hb) hs
  exact one_ne_zero (h z 0 1 (by simpa using hz)).2.2

/-- Each quadratic image in the odd residue field contains at least
    (p+1)/2 elements, so the two required images intersect. -/
private theorem unit_sum (hp : 2 < p) (ha : (a : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    ∃ x y : ZMod p, a * x^2 + b * y^2 = 1 := by
  let f : Polynomial (ZMod p) := C (a : ZMod p) * X^2
  let g : Polynomial (ZMod p) := C (b : ZMod p) * (X^2 - C (b : ZMod p)⁻¹)
  have hf : f.degree = 2 := degree_C_mul_X_pow 2 ha
  have hg : g.degree = 2 := by
    unfold g
    rw [degree_C_mul hb, degree_X_pow_sub_C (by decide : 0 < 2)]
    rfl
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact hp'.out.eq_two_or_odd.resolve_left hp.ne'
  obtain ⟨x, y, he⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  simp only [f, g, eval_C, eval_X, eval_pow, eval_mul, eval_sub, mul_sub, mul_inv_cancel₀ hb] at he
  exact ⟨x, y, by linear_combination he⟩

/-- Two units always give a local projective point at an odd prime. The
    lifted coordinate is z, whose residue is 1, so the root is simple. -/
theorem odd_units (hp : 2 < p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ ConicAnisotropic ℚ_[p] (a:ℚ) (b:ℚ) := by
  obtain ⟨x, y, hxy⟩ := unit_sum hp (mt (ZMod.natCast_eq_zero_iff _ _).mp ha)
    (mt (ZMod.natCast_eq_zero_iff _ _).mp hb)
  let n := a * x.val^2 + b * y.val^2
  have hn : (n : ZMod p) = 1 := by simpa [n] using hxy
  have hn' : (n : ZMod p) ≠ 0 := by rw [hn]; exact one_ne_zero
  obtain ⟨z,hz⟩ := lift_odd_square hp hn' (by rw [hn]; exact ⟨1, (one_mul 1).symm⟩)
  intro h
  have e := (h z x.val y.val (by simpa [n] using hz)).1
  have hn0 : n = 0 := by
    rw [e, zero_pow (by decide : 2 ≠ 0)] at hz
    exact_mod_cast hz.symm
  exact hn' (by simp [hn0])

end Selberg.QuaternionOrder
