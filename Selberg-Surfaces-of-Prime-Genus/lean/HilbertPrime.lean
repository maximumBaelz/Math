import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Squarefree

/-! A prime a for the Hilbert symbol (a, qr). Both q and r are
nonsquares modulo a, so qr is a square there. The symbol splits at
infinity. The congruence modulo eight also prescribes the place at two. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder

variable {q r a : ℕ}

private theorem crt_extra {m c : ℕ} (h : c.Coprime m) (hq : q.Prime)
    (ho : q ≠ 2) (hc : m.Coprime q) :
    ∃ d : ℕ, d.Coprime (m*q) ∧ d ≡ c [MOD m] ∧ ¬ IsSquare (d : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact ho)
  obtain ⟨d,h₁,h₂⟩ := Nat.chineseRemainder hc c u.val
  have he : (d : ZMod q) = u :=
    ((ZMod.natCast_eq_natCast_iff d u.val q).mpr h₂).trans (ZMod.natCast_zmod_val u)
  have hd : d.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    apply hu
    rw [← he, (ZMod.natCast_eq_zero_iff d q).mpr hd]
    exact ⟨0, by simp⟩
  exact ⟨d,Nat.Coprime.mul_right (h₁.gcd_eq.trans h) hd,h₁,he.symm ▸ hu⟩

def AtPrime (a q : ℕ) : Prop :=
  (q = 2 → a ≡ 5 [MOD 8]) ∧ (q ≠ 2 → ¬ IsSquare (a : ZMod q))

structure Suitable (a q r : ℕ) : Prop where
  isPrime : a.Prime
  large : max (max q r) 2 < a
  atQ : AtPrime a q
  atR : AtPrime a r
  atTwo : q ≠ 2 → r ≠ 2 → a ≡ 1 [MOD 8]

private theorem notSq {d : ℕ} (hd : ¬IsSquare (d : ZMod q))
    (e : a ≡ d [MOD q]) : ¬ IsSquare (a : ZMod q) := by
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr e]
  exact hd

private theorem eight (hq : q.Prime) (h : q ≠ 2) : Nat.Coprime 8 q :=
  ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm h)).pow_left 3

private theorem at_even (hr : r.Prime) (ho : r ≠ 2) : ∃ a, Suitable a 2 r := by
  obtain ⟨d,hd,h8,hn⟩ := crt_extra (by decide : Nat.Coprime 5 8) hr ho (eight hr ho)
  obtain ⟨a,hg,ha,he⟩ := Nat.forall_exists_prime_gt_and_modEq (max (max 2 r) 2)
    (Nat.mul_ne_zero (by decide : 8 ≠ 0) hr.ne_zero) hd
  refine ⟨a,ha,hg,⟨fun _ => ?_,fun h => (h rfl).elim⟩,
    ⟨fun e => (ho e).elim,fun _ => ?_⟩,fun h => (h rfl).elim⟩
  · exact (he.of_dvd (dvd_mul_right 8 r)).trans h8
  · exact notSq hn (he.of_dvd (dvd_mul_left r 8))

theorem auxiliary_prime (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    ∃ a, Suitable a q r := by
  by_cases hq2 : q = 2
  · subst q
    exact at_even hr (Ne.symm hne)
  by_cases hr2 : r = 2
  · subst r
    obtain ⟨a,h⟩ := at_even hq hq2
    exact ⟨a,h.isPrime, by rw [max_comm q 2]; exact h.large, h.atR, h.atQ,
      fun _ e => (e rfl).elim⟩
  obtain ⟨d,hd,h8,hn⟩ := crt_extra (by decide : Nat.Coprime 1 8) hq hq2 (eight hq hq2)
  obtain ⟨c,hc,he,hc'⟩ := crt_extra hd hr hr2
    ((eight hr hr2).mul_left ((Nat.coprime_primes hq hr).mpr hne))
  obtain ⟨a,hg,ha,he'⟩ := Nat.forall_exists_prime_gt_and_modEq (max (max q r) 2)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide : 8 ≠ 0) hq.ne_zero) hr.ne_zero) hc
  have h := (he'.of_dvd (dvd_mul_right (8*q) r)).trans he
  exact ⟨a,ha,hg,⟨fun e => (hq2 e).elim, fun _ => notSq hn (h.of_dvd (dvd_mul_left q 8))⟩,
    ⟨fun e => (hr2 e).elim,fun _ => notSq hc' (he'.of_dvd (dvd_mul_left r (8*q)))⟩,
    fun _ _ => (h.of_dvd (dvd_mul_right 8 q)).trans h8⟩

theorem Suitable.mod_four (h : Suitable a q r) : a % 4 = 1 := by
  have hh : a ≡ 1 [MOD 8] ∨ a ≡ 5 [MOD 8] := by
    by_cases eq : q = 2
    · exact Or.inr (h.atQ.1 eq)
    by_cases er : r = 2
    · exact Or.inr (h.atR.1 er)
    exact Or.inl (h.atTwo eq er)
  rcases hh with h|h <;> exact Nat.ModEq.of_dvd (show 4 ∣ 8 by decide) h

theorem AtPrime.reverse [Fact a.Prime] (p : q.Prime) (ha : 2 < a) (h4 : a % 4 = 1)
    (h : AtPrime a q) : ¬ IsSquare (q : ZMod a) := by
  by_cases eq : q = 2
  · subst q
    rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff ha.ne']
    have h8 : a % 8 = 5 := h.1 rfl
    omega
  let : Fact q.Prime := ⟨p⟩
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 eq]
  exact h.2 eq

theorem Suitable.split_here (h : Suitable a q r) (hq : q.Prime) (hr : r.Prime) :
    ¬ a ∣ q*r ∧ IsSquare ((q*r : ℕ) : ZMod a) := by
  let : Fact a.Prime := ⟨h.isPrime⟩
  have hn : 2 < a := (max_lt_iff.mp h.large).2
  have hq' := (legendreSym.eq_neg_one_iff' a).mpr (h.atQ.reverse hq hn h.mod_four)
  have hr' := (legendreSym.eq_neg_one_iff' a).mpr (h.atR.reverse hr hn h.mod_four)
  have he : legendreSym a ((q*r : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_mul,legendreSym.mul,hq',hr']
    norm_num
  have h0 : (((q*r : ℕ) : ℤ) : ZMod a) ≠ 0 := by
    intro hz
    have ht := (legendreSym.eq_zero_iff a _).mpr hz
    rw [he] at ht
    exact one_ne_zero ht
  refine ⟨?_,by simpa only [Int.cast_natCast] using (legendreSym.eq_one_iff a h0).mp he⟩
  rw [← ZMod.natCast_eq_zero_iff]
  simpa only [Int.cast_natCast] using h0

end Selberg.QuaternionOrder

