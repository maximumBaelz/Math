import PrimeGenus
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.FieldSimp

/-! Simultaneously growing genus and trace length. The progression used here
is slightly narrower than in the paper, so only elementary primes ≡ 1 are needed. -/
set_option autoImplicit false
noncomputable section
namespace Selberg
open Matrix
open scoped MatrixGroups

theorem square_mod_prime {p : ℕ} [Fact p.Prime] (hp8 : p ≡ 1 [MOD 8])
    (d : ℕ) (hd : p ≡ 1 [MOD d]) : IsSquare (d : ZMod p) := by
  induction d using Nat.recOnMul with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | prime q hq =>
    by_cases he : q = 2
    · subst q
      have hp2 : p ≠ 2 := by intro h; subst p; revert hp8; decide
      rw [Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
    · let _ : Fact q.Prime := ⟨hq⟩
      have hp4 : p % 4 = 1 := Nat.ModEq.of_dvd (show 4 ∣ 8 by decide) hp8
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 he).mpr
      refine ⟨1, ?_⟩
      simpa using (ZMod.natCast_eq_natCast_iff p 1 q).mpr hd
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha (hd.of_dvd (dvd_mul_right a b))).mul (hb (hd.of_dvd (dvd_mul_left b a)))

/-- Explicit conversion from a nonzero square discriminant to a simple modular root. -/
theorem lift_of_discriminant {p : ℕ} [Fact p.Prime] (hp : 2 < p) (t : ℤ)
    (hs : IsSquare ((t : ZMod p)^2 - 4)) (hn : (t : ZMod p)^2 - 4 ≠ 0) :
    ∃ r : ℚ_[p], r^2 - (t : ℚ_[p])*r + 1 = 0 := by
  obtain ⟨b, hb⟩ := hs
  have hb0 : b ≠ 0 := by intro e; apply hn; rw [hb, e, zero_mul]
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp this)
  let z : ZMod p := ((t : ZMod p) + b) / 2
  have hz : 2*z - t = b := by
    dsimp [z]
    field_simp
    ring
  have he : z^2 - (t : ZMod p)*z + 1 = 0 := by
    apply (mul_eq_zero.mp (show (2 : ZMod p)^2 * (z^2 - (t : ZMod p)*z + 1) = 0 by
      linear_combination -hb + (2*z - (t : ZMod p) + b)*hz)).resolve_left
    exact pow_ne_zero _ h2
  apply lift_root t (z.val : ℤ)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact he
  · intro h
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at e
    rw [ZMod.natCast_zmod_val, hz] at e
    exact hb0 e

def modulus (T : ℕ) := 8 * Nat.factorial (T^2)

theorem trace_escape {p T : ℕ} [Fact p.Prime] (hp : 2 < p) (hpT : T^2 < p)
    (hpmod : p ≡ 1 [MOD modulus T]) {t : ℤ} (w : LocalUnit p t)
    (ht : 2 < |t|) : (T : ℤ) < |t| := by
  by_contra! h
  have hsq : 4 < t^2 := by nlinarith [sq_abs t]
  have hub : t^2 ≤ (T : ℤ)^2 := by nlinarith [sq_abs t, abs_nonneg t]
  let d := (t^2 - 4).toNat
  have ed : (d : ℤ) = t^2 - 4 := Int.toNat_of_nonneg (by omega)
  have hpos : 0 < d := by omega
  have hle : d ≤ T^2 := by exact_mod_cast (show (d : ℤ) ≤ (T : ℤ)^2 by omega)
  have hn : (d : ZMod p) ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt hle hpT))
  have hm : d ∣ modulus T := dvd_mul_of_dvd_right (Nat.dvd_factorial hpos hle) _
  have hs := square_mod_prime (hpmod.of_dvd (dvd_mul_right _ _)) d (hpmod.of_dvd hm)
  have e : (d : ZMod p) = (t : ZMod p)^2 - 4 := by
    have ht' := congrArg (fun x : ℤ => (x : ZMod p)) ed
    simpa using ht'
  rw [e] at hs hn
  obtain ⟨r, hr⟩ := lift_of_discriminant hp t hs hn
  exact hsq.ne' (trace_sq_of_root w r hr)

end Selberg

