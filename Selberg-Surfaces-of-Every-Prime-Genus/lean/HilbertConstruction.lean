import HilbertPrime
import QTwo
import AOrderOdd
import AOrderExistence
import LocalArithmetic

/-! Explicit quaternion algebras for *all* pairs of distinct primes.
No use of global quaternion classification. -/
set_option autoImplicit false
noncomputable section
namespace Selberg
open QuaternionOrder

variable {q r a p : ℕ}

private theorem nonsplit_one (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (h : AtPrime a q) [Fact q.Prime] :
    ConicAnisotropic ℚ_[q] (a:ℚ) ((q*r:ℕ):ℚ) := by
  by_cases h₂ : q = 2
  · subst q
    exact two_ram (h.1 rfl) (hr.odd_of_ne_two hne.symm)
  have hnd := (Nat.squarefree_iff_prime_squarefree.mp (squarefree_level hq hr hne)) q hq
  rw [← sq] at hnd
  exact odd_ram (lt_of_le_of_ne hq.two_le (Ne.symm h₂)) (h.2 h₂) (dvd_mul_right q r) hnd

private theorem not_dvd_other (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : ¬p ∣ q :=
  hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr h)

theorem two_prime_conics : TwoPrimeConics := by
  intro q r hq hr hne
  obtain ⟨a,h⟩ := auxiliary_prime hq hr hne
  have ha : 0 < (a:ℚ) := by exact_mod_cast h.isPrime.pos
  have hb : ((q*r:ℕ):ℚ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero hq.ne_zero hr.ne_zero
  refine ⟨(a:ℚ),((q*r:ℕ):ℚ), (splitting_iff_real_conic ha.ne' hb).mp
    (splitFirst ha hb), ?_⟩
  intro p fp
  have hp := fp.out
  constructor
  · intro bad
    by_contra hc
    push Not at hc
    by_cases hp2 : p = 2
    · subst p
      exact two_unit (h.atTwo (Ne.symm hc.1) (Ne.symm hc.2)) bad
    have ho := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    by_cases eq : p = a
    · subst p
      obtain ⟨hn,hs⟩ := h.split_here hq hr
      exact odd_square ho hn hs bad
    have hn : ¬p ∣ q*r := fun d => Or.elim (hp.dvd_mul.mp d)
      (not_dvd_other hp hq hc.1) (not_dvd_other hp hr hc.2)
    exact odd_units ho (not_dvd_other hp h.isPrime eq) hn bad
  · rintro (rfl|rfl)
    · exact nonsplit_one hq hr hne h.atQ
    · rw [Nat.mul_comm]
      exact nonsplit_one hr hq hne.symm h.atR

theorem constructed_orders : OrderExistence orderFamily :=
  order_existence_of_conics two_prime_conics

end Selberg

