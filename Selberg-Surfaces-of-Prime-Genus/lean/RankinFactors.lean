import RankinRecurrence
import RankinPrimes

/-!
# Factoring the shells of the hexagonal form

Pairs encode x + yη with η² = η − 1.  For an element α of prime norm p,
multiplication by α and by its conjugate give two injections from the
shell of norm n into the shell of norm pn.  Their images cover the
latter.  Away from p = 3 the overlap consists precisely of multiples
of p.  At p = 3 the two images coincide.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace Fill.Surface.Rankin
open Rows

def times (a v : Row) : Row :=
  (a.1*v.1 - a.2*v.2, a.2*v.1 + (a.1+a.2)*v.2)

def bar (a : Row) : Row := (a.1+a.2,-a.2)

@[simp] lemma bar_bar (a : Row) : bar (bar a) = a := by
  ext <;> simp [bar]

@[simp] lemma norm_bar (a : Row) : normIndex (bar a) = normIndex a := by
  apply Int.ofNat_inj.mp
  rw [normIndex_cast, normIndex_cast]
  simp only [bar]
  ring

lemma norm_times (a v : Row) : normIndex (times a v) = normIndex a * normIndex v := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, normIndex_cast, normIndex_cast, normIndex_cast]
  simp only [times]
  ring

lemma times_cancel (a v : Row) : times (bar a) (times a v) = enlarge (normIndex a) v := by
  ext <;> simp only [times,bar,enlarge,normIndex_cast] <;> ring

variable {p n : ℕ} {a v : Row}

lemma enlarge_inj (hp : p.Prime) : Function.Injective (enlarge p) := by
  have h : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  exact fun _ _ he => Prod.ext
    (mul_left_cancel₀ h (congrArg Prod.fst he)) (mul_left_cancel₀ h (congrArg Prod.snd he))

lemma times_inj (hp : p.Prime) (ha : normIndex a = p) : Function.Injective (times a) := by
  intro x y he
  have hh := congrArg (times (bar a)) he
  rw [times_cancel, times_cancel, ha] at hh
  exact enlarge_inj hp hh

lemma second_nonzero (hp : p.Prime) (ha : normIndex a = p) : (a.2 : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h2
  have h1 := norm_zero_mod (v := a) (dvd_of_eq ha.symm)
  simp [h2] at h1
  obtain ⟨u,rfl⟩ := enlarged_iff.mpr ⟨h1,h2⟩
  rw [norm_enlarge] at ha
  have he : p * normIndex u = 1 := mul_left_cancel₀ hp.ne_zero (ha.trans (mul_one p).symm)
  exact hp.ne_one (Nat.eq_one_of_dvd_one ⟨_,he.symm⟩)

lemma times_multiple (hp : p.Prime) (ha : normIndex a = p) :
    (∃ u, enlarge p u = times (bar a) v) ↔ ((times (bar a) v).2 : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [enlarged_iff]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have he : (a.2 : ZMod p) * (times (bar a) v).1 +
      ((a.1 : ZMod p) + a.2) * (times (bar a) v).2 = 0 := by
    simp only [times,bar]
    push_cast
    linear_combination (v.2 : ZMod p) * norm_zero_mod (v := a) (dvd_of_eq ha.symm)
  rw [h,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (second_nonzero hp ha)

lemma factor_iff (hp : p.Prime) (ha : normIndex a = p) :
    v ∈ times a '' shell n ↔
    v ∈ shell (p*n) ∧ ((times (bar a) v).2 : ZMod p) = 0 := by
  rw [← times_multiple hp ha]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨by rw [mem_shell,norm_times,ha,mem_shell.mp hu], u, by rw [times_cancel,ha]⟩
  · rintro ⟨hv,u,hu⟩
    have hb : normIndex (bar a) = p := (norm_bar a).trans ha
    have h : times a u = v := by
      apply times_inj hp hb
      rw [times_cancel,ha]
      exact hu
    refine ⟨u, ?_, h⟩
    rw [← h,mem_shell,norm_times,ha] at hv
    exact mul_left_cancel₀ hp.ne_zero hv

lemma factor_bar_iff (hp : p.Prime) (ha : normIndex a = p) :
    v ∈ times (bar a) '' shell n ↔ v ∈ shell (p*n) ∧ ((times a v).2 : ZMod p) = 0 := by
  simpa only [bar_bar] using
    (factor_iff (n := n) (v := v) hp ((norm_bar a).trans ha))

lemma shell_union (hp : p.Prime) (ha : normIndex a = p) (n : ℕ) :
    times a '' shell n ∪ times (bar a) '' shell n = shell (p*n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  ext v
  rw [mem_union,factor_iff hp ha,factor_bar_iff hp ha,← and_or_left]
  refine ⟨And.left,fun hv => ⟨hv,?_⟩⟩
  have hd : p ∣ normIndex v := by rw [mem_shell.mp hv]; exact dvd_mul_right _ _
  rw [← mul_eq_zero]
  simp only [times,bar]
  push_cast
  linear_combination (v.2 : ZMod p)^2 * norm_zero_mod (v := a) (dvd_of_eq ha.symm)
    - (a.2 : ZMod p)^2 * norm_zero_mod hd

def multiples (p n : ℕ) : Set Row :=
  {v ∈ shell (p*n) | (v.1 : ZMod p) = 0 ∧ (v.2 : ZMod p) = 0}

lemma trace_nonzero (hp : p.Prime) (ha : normIndex a = p) (h3 : p ≠ 3) :
    (2 * (a.1 : ZMod p) + a.2) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  have ht : (3 : ZMod p) * (a.2 : ZMod p)^2 = 0 := by
    linear_combination 4 * norm_zero_mod (v := a) (dvd_of_eq ha.symm)
      - (2 * (a.1 : ZMod p) + a.2) * h
  have hh := (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (second_nonzero hp ha))
  have hc : ((3 : ℕ) : ZMod p) = 0 := by simpa only [Nat.cast_ofNat] using hh
  have hd := (CharP.cast_eq_zero_iff (ZMod p) p 3).mp hc
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd).elim hp.ne_one h3

lemma shell_inter (hp : p.Prime) (ha : normIndex a = p) (h3 : p ≠ 3) (n : ℕ) :
    times a '' shell n ∩ times (bar a) '' shell n = multiples p n := by
  let _ : Fact p.Prime := ⟨hp⟩
  ext v
  rw [mem_inter_iff,factor_iff hp ha,factor_bar_iff hp ha]
  constructor
  · rintro ⟨⟨hv,h⟩,⟨_,h'⟩⟩
    simp only [times,bar] at h h'
    push_cast at h h'
    have he : (2 * (a.1 : ZMod p) + a.2) * (v.2 : ZMod p) = 0 := by
      linear_combination h + h'
    have h2 := (mul_eq_zero.mp he).resolve_left (trace_nonzero hp ha h3)
    rw [h2,mul_zero,add_zero] at h'
    exact ⟨hv,(mul_eq_zero.mp h').resolve_left (second_nonzero hp ha),h2⟩
  · rintro ⟨hv,h1,h2⟩
    exact ⟨⟨hv, by simp [times,h1,h2]⟩, ⟨hv, by simp [times,h1,h2]⟩⟩

lemma ramified_shell (n : ℕ) : times (1,1) '' shell n = shell (3*n) := by
  have hp : Nat.Prime 3 := by decide
  have ha : normIndex (1,1) = 3 := by norm_num [normIndex]
  ext v
  rw [factor_iff hp ha]
  refine ⟨And.left,fun hv => ⟨hv,?_⟩⟩
  have hd : 3 ∣ normIndex v := by rw [mem_shell.mp hv]; exact dvd_mul_right _ _
  have ht : (3 : ZMod 3) = 0 := by decide
  apply sq_eq_zero_iff.mp
  simp only [times,bar]
  push_cast
  linear_combination norm_zero_mod hd - ((v.1 : ZMod 3) * v.2) * ht

end Fill.Surface.Rankin
