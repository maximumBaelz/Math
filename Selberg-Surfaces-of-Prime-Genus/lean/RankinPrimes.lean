import RankinArithmetic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic

/-!
# Which primes split for the form x² + xy + y²?

For p ≡ 1 (mod 3), Cauchy's theorem gives a nontrivial cube root of
unity modulo p.  Two points of a small square have the same residue
under (x,y) ↦ x − ry.  The norm of their difference lies strictly
between zero and 3p, is divisible by p, and cannot be 2p because an
even norm is divisible by four.  This proves existence of a vector of
norm p without any assumption about ideal classes.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace Fill.Surface.Rankin
open Rows

variable {p : ℕ}

lemma cast_norm (v : Row) (p : ℕ) : (normIndex v : ZMod p) =
    (v.1 : ZMod p)^2 + (v.1 : ZMod p) * (v.2 : ZMod p) + (v.2 : ZMod p)^2 := by
  rw [← Int.cast_natCast, normIndex_cast]
  push_cast
  rfl

lemma norm_zero_mod {v : Row} (hd : p ∣ normIndex v) :
    (v.1 : ZMod p)^2 + (v.1 : ZMod p) * (v.2 : ZMod p) + (v.2 : ZMod p)^2 = 0 := by
  rw [← cast_norm]
  exact (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hd

lemma inert_root (hp : p.Prime) (h2 : p % 3 = 2) (r : ZMod p)
    (hr : r^2 + r + 1 = 0) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc : r ^ 3 = 1 := by linear_combination (r-1) * hr
  have hone : r ≠ 1 := by
    intro he
    rw [he] at hr
    have ht : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hr
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp ht
    have hh := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
    omega
  have hz : r ≠ 0 := by intro h; rw [h] at hc; simp at hc
  have hd := ZMod.orderOf_dvd_card_sub_one hz
  rw [orderOf_eq_prime hc hone] at hd
  omega

lemma inert_pair (hp : p.Prime) (h2 : p % 3 = 2) {x y : ZMod p}
    (h : x^2 + x*y + y^2 = 0) : x = 0 ∧ y = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hy : y = 0
  · simp [hy] at h
    exact ⟨h,hy⟩
  · exfalso
    apply inert_root hp h2 (x/y)
    field_simp
    linear_combination h

lemma split_root (hp : p.Prime) (h1 : p % 3 = 1) :
    ∃ r : ZMod p, r^2 + r + 1 = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_units, ZMod.card]
    omega
  obtain ⟨r,hr⟩ := exists_prime_orderOf_dvd_card 3 hd
  have he : orderOf (r : ZMod p) = 3 := orderOf_units.trans hr
  obtain ⟨hc,hn⟩ := orderOf_eq_prime_iff.mp he
  refine ⟨r, (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)⟩
  linear_combination hc

def enlarge (p : ℕ) (v : Row) : Row := (p*v.1, p*v.2)

lemma norm_enlarge (p : ℕ) (v : Row) :
    normIndex (enlarge p v) = p * (p * normIndex v) := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Nat.cast_mul, normIndex_cast, normIndex_cast]
  simp only [enlarge]
  ring

lemma enlarged_iff {v : Row} :
    (∃ u, enlarge p u = v) ↔ (v.1 : ZMod p) = 0 ∧ (v.2 : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),Prod.ext ha.symm hb.symm⟩

lemma four_dvd_even {v : Row} (h : 2 ∣ normIndex v) : 4 ∣ normIndex v := by
  have hp := inert_pair (by decide : Nat.Prime 2) (by decide) (norm_zero_mod h)
  obtain ⟨u,rfl⟩ := enlarged_iff.mpr hp
  rw [norm_enlarge, ← mul_assoc]
  exact dvd_mul_right _ _

lemma norm_nonzero {v : Row} (hv : v ≠ 0) : normIndex v ≠ 0 := by
  intro h
  have he := normIndex_cast v
  rw [h,Nat.cast_zero] at he
  have h0 : v.1^2 + v.2^2 ≤ 0 := by nlinarith [sq_nonneg (v.1 + v.2)]
  have h1 : v.1^2 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have h2 : v.2^2 = 0 := by nlinarith [sq_nonneg v.2]
  exact hv (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

lemma prime_sqrt_lt (hp : p.Prime) : p.sqrt^2 < p := by
  apply lt_of_le_of_ne (Nat.sqrt_le' p)
  intro he
  have hd : p ∣ p.sqrt * p.sqrt := by rw [← sq, he]
  have hn := Nat.not_dvd_of_pos_of_lt (Nat.sqrt_pos.mpr hp.pos) (Nat.sqrt_lt_self hp.one_lt)
  exact (hp.dvd_mul.mp hd).elim hn hn

lemma small_pair (hp : p.Prime) (r : ZMod p) (hr : r^2 + r + 1 = 0) :
    ∃ v : Row, normIndex v ≠ 0 ∧ p ∣ normIndex v ∧ normIndex v < 3*p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let k := p.sqrt
  let f (u : Fin (k+1) × Fin (k+1)) : ZMod p :=
    (u.1.val : ZMod p) - r * (u.2.val : ZMod p)
  have hc : Fintype.card (ZMod p) < Fintype.card (Fin (k+1) × Fin (k+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨u,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let diff (i j : Fin (k+1)) : ℤ := (i.val : ℤ) - j.val
  let v : Row := (diff u.1 w.1, diff u.2 w.2)
  refine ⟨v, norm_nonzero ?_, ?_, ?_⟩
  · intro h
    have h1 : diff u.1 w.1 = 0 := congrArg Prod.fst h
    have h2 : diff u.2 w.2 = 0 := congrArg Prod.snd h
    unfold diff at h1 h2
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have h : (v.1 : ZMod p) = r * (v.2 : ZMod p) := by
      simp only [v,diff,Int.cast_sub,Int.cast_natCast]
      unfold f at he
      linear_combination he
    apply (CharP.cast_eq_zero_iff (ZMod p) p _).mp
    rw [cast_norm, h]
    linear_combination (v.2 : ZMod p)^2 * hr
  · have bound (i j : Fin (k+1)) : diff i j ^ 2 < (p : ℤ) := by
      have h : |diff i j| ≤ (k : ℤ) := abs_le.mpr (by unfold diff; omega)
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hs
      exact lt_of_le_of_lt hs (by exact_mod_cast prime_sqrt_lt hp)
    have h1 : v.1^2 < (p : ℤ) := bound _ _
    have h2 : v.2^2 < (p : ℤ) := bound _ _
    apply Int.ofNat_lt.mp
    rw [normIndex_cast, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [sq_nonneg (v.1-v.2)]

theorem split_norm (hp : p.Prime) (h1 : p % 3 = 1) : ∃ v : Row, normIndex v = p := by
  obtain ⟨r,hr⟩ := split_root hp h1
  obtain ⟨v,hv,⟨m,hm⟩,hlt⟩ := small_pair hp r hr
  rw [hm,mul_comm 3 p] at hlt
  have h3 := (mul_lt_mul_iff_right₀ hp.pos).mp hlt
  have h0 : m ≠ 0 := right_ne_zero_of_mul (hm ▸ hv : p*m ≠ 0)
  have h2 : m ≠ 2 := by
    intro h
    rw [h,mul_comm] at hm
    have hd := four_dvd_even (v := v) (by rw [hm]; exact dvd_mul_right _ _)
    rw [hm] at hd
    have := hp.eq_two_or_odd
    omega
  have hone : m = 1 := by omega
  exact ⟨v,by simpa [hone] using hm⟩

end Fill.Surface.Rankin
