import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree

/-! Local arithmetic for the two-prime discriminants. No spectral or geometric inputs. -/
set_option autoImplicit false
noncomputable section
namespace Selberg
open Polynomial

/-- A simple root of X² - tX + 1 modulo q lifts to a root in the local field. -/
theorem lift_root {q : ℕ} [Fact q.Prime] (t a : ℤ)
    (h : (q : ℤ) ∣ a^2 - t*a + 1) (hd : ¬ (q : ℤ) ∣ 2*a - t) :
    ∃ r : ℚ_[q], r^2 - (t : ℚ_[q])*r + 1 = 0 := by
  let P : Polynomial ℤ := X^2 - C t * X + 1
  have hv : P.aeval (a : ℤ_[q]) = ((a^2 - t*a + 1 : ℤ) : ℤ_[q]) := by
    simp [P]
  have hv' : P.derivative.aeval (a : ℤ_[q]) = ((2*a - t : ℤ) : ℤ_[q]) := by
    norm_num [P]
    left
    rw [show (2 : Polynomial ℤ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
  have hu : ‖((2*a - t : ℤ) : ℤ_[q])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    exact le_of_not_gt (fun lt => hd (PadicInt.norm_intCast_lt_one_iff.mp lt))
  have he : ‖P.aeval (a : ℤ_[q])‖ < ‖P.derivative.aeval (a : ℤ_[q])‖ ^ 2 := by
    rw [hv, hv', hu, one_pow]
    exact PadicInt.norm_intCast_lt_one_iff.mpr h
  obtain ⟨z, hz, _⟩ := hensels_lemma he
  have hz' : z^2 - (t : ℤ_[q])*z + 1 = 0 := by simpa [P] using hz
  exact ⟨z, by exact_mod_cast congrArg (fun x : ℤ_[q] => (x : ℚ_[q])) hz'⟩

theorem small_trace_root {q : ℕ} [Fact q.Prime] (hq : q = 13 ∨ q = 37)
    (t : ℤ) (lo : -2 < t) (hi : t < 2) :
    ∃ r : ℚ_[q], r^2 - (t : ℚ_[q])*r + 1 = 0 := by
  rcases hq with rfl | rfl
  · interval_cases t
    · exact lift_root _ 3 (by decide) (by decide)
    · exact lift_root _ 5 (by decide) (by decide)
    · exact lift_root _ 4 (by decide) (by decide)
  · interval_cases t
    · exact lift_root _ 10 (by decide) (by decide)
    · exact lift_root _ 6 (by decide) (by decide)
    · exact lift_root _ 11 (by decide) (by decide)

/-- A root of the split quadratic in a division algebra must be central. -/
theorem scalar_of_split {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    (u : D) (t r : K) (hr : r^2 - t*r + 1 = 0)
    (hu : u^2 - algebraMap K D t * u + 1 = 0) :
    ∃ x : K, u = algebraMap K D x := by
  let f := algebraMap K D
  have hrs : r*(t-r) = 1 := by linear_combination -hr
  have hprod : (u - f r) * (u - f (t-r)) = 0 := by
    have comm : f (t-r) * u = u * f (t-r) := Algebra.commutes _ _
    rw [sub_mul, mul_sub, mul_sub, ← comm, ← map_mul, hrs, map_one]
    calc
      _ = u*u - (f (t-r)*u + f r*u) + 1 := by abel
      _ = 0 := by rw [← add_mul, ← map_add, sub_add_cancel, ← sq]; exact hu
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨r, sub_eq_zero.mp h⟩
  · exact ⟨t-r, sub_eq_zero.mp h⟩

/-- Local data supplied by a norm-one element and its reduced trace after completion. -/
structure LocalUnit (q : ℕ) [Fact q.Prime] (t : ℤ) where
  D : Type
  [div : DivisionRing D]
  [alg : Algebra ℚ_[q] D]
  u : D
  tr : D → ℚ_[q]
  scalar : ∀ x, tr (algebraMap ℚ_[q] D x) = 2*x
  trace_eq : tr u = t
  characteristic : u^2 - algebraMap ℚ_[q] D (t : ℚ_[q]) * u + 1 = 0

/-- Splitting a reduced characteristic polynomial forces discriminant zero. -/
theorem trace_sq_of_root {q : ℕ} [Fact q.Prime] {t : ℤ} (w : LocalUnit q t)
    (r : ℚ_[q]) (hr : r^2 - (t : ℚ_[q])*r + 1 = 0) : t^2 = 4 := by
  let := w.div
  let := w.alg
  obtain ⟨x, hx⟩ := scalar_of_split w.u (t : ℚ_[q]) r hr w.characteristic
  have ht := w.trace_eq
  rw [hx, w.scalar] at ht
  have hc := w.characteristic
  rw [hx, ← map_pow, ← map_mul, ← map_sub, ← map_one (algebraMap ℚ_[q] w.D),
      ← map_add, ← map_zero (algebraMap ℚ_[q] w.D)] at hc
  have e := (algebraMap ℚ_[q] w.D).injective hc
  have h4 : (t : ℚ_[q]) ^ 2 = 4 := by
    linear_combination -4 * e + (2 * x - (t : ℚ_[q])) * ht
  exact_mod_cast h4

theorem no_small_trace {q : ℕ} [Fact q.Prime] (hq : q = 13 ∨ q = 37)
    {t : ℤ} (lo : -2 < t) (hi : t < 2) (w : LocalUnit q t) : False := by
  obtain ⟨r, hr⟩ := small_trace_root hq t lo hi
  have h4' := trace_sq_of_root w r hr
  interval_cases t <;> norm_num at h4'

/-- The exceptional prime 13 uses discriminant 37 · 5. -/
theorem choose_pair {p : ℕ} (hp : p.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ (q = 13 ∨ q = 37) ∧
      (q-1)*(r-1) = 12*(p-1) := by
  by_cases e : p = 13
  · subst p
    exact ⟨37, 5, by decide, by decide, by decide, Or.inr rfl, by decide⟩
  · exact ⟨13, p, by decide, hp, Ne.symm e, Or.inl rfl, rfl⟩

theorem squarefree_level {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    Squarefree (q*r) :=
  (Nat.squarefree_mul ((Nat.coprime_primes hq hr).mpr hne)).mpr
    ⟨hq.prime.squarefree, hr.prime.squarefree⟩

end Selberg

