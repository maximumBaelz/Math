import RankinArithmetic

/-!
# Local recurrences for the hexagonal representation count

Multiples of a prime and divisors coprime to it give two disjoint
parts of each divisor sum.  The recurrence so obtained determines the
whole function from its value at one.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace Fill.Surface.Rankin
open Rows

lemma chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  unfold chi
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> norm_num [ha,hb]

def shiftDown (p : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  if p ∣ n then f (n / p) else 0

def LocalLaw (f : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, n ≠ 0 →
    f (p*n) + chi p * shiftDown p f n = (1 + chi p) * f n

lemma divisor_multiples {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ d ∈ (p*n).divisors with p ∣ d, chi d) = chi p * divSum n := by
  rw [divSum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun d _ => p*d) ?_ ?_ ?_ (fun d _ => (chi_mul p d).symm)
  · intro d hd
    have h := Nat.mem_divisors.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left p h.1,
      mul_ne_zero hp.ne_zero h.2⟩, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hp.ne_zero h
  · intro b hb
    obtain ⟨hb,⟨d,rfl⟩⟩ := Finset.mem_filter.mp hb
    have h := Nat.mem_divisors.mp hb
    exact ⟨d, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos h.1,
      right_ne_zero_of_mul h.2⟩, rfl⟩

lemma divisor_nonmultiples {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Finset.filter (fun d => ¬ p ∣ d) (p*n).divisors) =
    (Finset.filter (fun d => ¬ p ∣ d) n.divisors) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,hn⟩,h⟩
    exact ⟨⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd,
      right_ne_zero_of_mul hn⟩,h⟩
  · rintro ⟨⟨hd,hn⟩,h⟩
    exact ⟨⟨hd.trans (dvd_mul_left _ _),mul_ne_zero hp.ne_zero hn⟩,h⟩

theorem divSum_law : LocalLaw divSum := by
  intro p hp n _
  have h := Finset.sum_filter_add_sum_filter_not (p*n).divisors (fun d => p ∣ d) chi
  have h' := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => p ∣ d) chi
  rw [divisor_multiples hp n, divisor_nonmultiples hp n] at h
  have e : (∑ d ∈ n.divisors with p ∣ d, chi d) = chi p * shiftDown p divSum n := by
    by_cases hn : p ∣ n
    · simp only [shiftDown, hn, ↓reduceIte]
      obtain ⟨m,rfl⟩ := hn
      rw [Nat.mul_div_cancel_left m hp.pos]
      exact divisor_multiples hp m
    · simp only [shiftDown, hn, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun d hd =>
        (hn ((Finset.mem_filter.mp hd).2.trans
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1)).elim
  rw [e] at h'
  unfold divSum at *
  linarith

def shell (n : ℕ) : Set Row := normIndex ⁻¹' {n}
lemma mem_shell {v : Row} {n : ℕ} : v ∈ shell n ↔ normIndex v = n := Iff.rfl
lemma shell_finite (n : ℕ) : (shell n).Finite := reps_finite n
lemma reps_eq (n : ℕ) : reps n = (shell n).ncard := Nat.card_coe_set_eq _

lemma shell_one : shell 1 = {(-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0)} := by
  ext ⟨a,b⟩
  constructor
  · intro h
    have he := normIndex_cast (a,b)
    rw [mem_shell.mp h] at he
    change ((1 : ℕ) : ℤ) = a^2 + a*b + b^2 at he
    have h0 : a^2 + b^2 ≤ 2 := by norm_num at he; nlinarith [sq_nonneg (a+b)]
    have h1 : |a| ≤ 1 := by
      by_contra! hh
      have ha : 2 ≤ |a| := by omega
      have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) ha 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg b]
    have h2 : |b| ≤ 1 := by
      by_contra! hh
      have hb : 2 ≤ |b| := by omega
      have := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hb 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg a]
    obtain ⟨ha,ha'⟩ := abs_le.mp h1
    obtain ⟨hb,hb'⟩ := abs_le.mp h2
    interval_cases a <;> interval_cases b <;> norm_num at he <;> norm_num
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      norm_num [mem_shell,normIndex]

lemma reps_one : reps 1 = 6 := by
  rw [reps_eq, shell_one]
  norm_num

def count (n : ℕ) : ℝ := reps n

theorem representation_of_law (hc : LocalLaw count) : RepresentationCount := by
  change ∀ n : ℕ, n ≠ 0 → count n = 6 * divSum n
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · norm_num [h1, count, reps_one, divSum, chi]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm := right_ne_zero_of_mul hn
    have hlt : m < p*m := by nlinarith [hp.one_lt, Nat.pos_of_ne_zero hm]
    have e : shiftDown p count m = 6 * shiftDown p divSum m := by
      unfold shiftDown
      split
      next hd =>
        have hm' : m / p ≠ 0 := by
          intro hz
          have he := Nat.mul_div_cancel' hd
          rw [hz, mul_zero] at he
          exact hm he.symm
        exact ih _ (lt_of_le_of_lt (Nat.div_le_self m p) hlt) hm'
      next => ring
    have eq := hc p hp m hm
    rw [e, ih m hlt hm] at eq
    linarith [divSum_law p hp m hm]

end Fill.Surface.Rankin
