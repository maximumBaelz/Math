import Orbifold
import Mathlib.NumberTheory.ZetaValues

/-!
# Removing primitivity at exponent two

We keep both signs of a primitive row.  Decomposing an arbitrary nonzero
row as its positive gcd times such a row accounts for the factor ζ(4).
The second factor of two comes from the normalization in `Rows.E`.
-/

set_option autoImplicit false
noncomputable section
open Real Set UpperHalfPlane

namespace Fill.Surface.Rankin
open Rows

abbrev Prim := {v : Row // IsCoprime v.1 v.2}
abbrev Nonzero := {v : Row // v ≠ 0}

def scale (p : ℕ × Prim) : Row :=
  (↑(p.1 + 1) * p.2.val.1, ↑(p.1 + 1) * p.2.val.2)

lemma gcd_scale (p : ℕ × Prim) : (scale p).1.gcd (scale p).2 = p.1 + 1 := by
  simp only [scale, Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp p.2.property,
    mul_one, Int.natAbs_natCast]

lemma scale_ne_zero (p : ℕ × Prim) : scale p ≠ 0 := by
  intro h
  have hg := gcd_scale p
  rw [h] at hg
  simp at hg

lemma scale_injective : Function.Injective scale := by
  rintro ⟨n,u⟩ ⟨m,v⟩ h
  have hnm : n + 1 = m + 1 :=
    (gcd_scale (n,u)).symm.trans (h ▸ gcd_scale (m,v))
  obtain rfl : n = m := Nat.add_right_cancel hnm
  have hn : (↑(n+1) : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
  exact Prod.ext rfl (Subtype.ext (Prod.ext
    (mul_left_cancel₀ hn (congrArg Prod.fst h))
    (mul_left_cancel₀ hn (congrArg Prod.snd h))))

lemma scale_hits {v : Row} (hv : v ≠ 0) : ∃ p, scale p = v := by
  obtain ⟨c,d⟩ := v
  have h : c.gcd d ≠ 0 := by
    intro hh
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp hh
    exact hv rfl
  have hp : IsCoprime (c / ↑(c.gcd d)) (d / ↑(c.gcd d)) :=
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (p := c) (q := d)
      (Int.ofNat_ne_zero.mpr h)
  refine ⟨(c.gcd d - 1, ⟨(_, _), hp⟩), ?_⟩
  simp only [scale, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)]
  exact Prod.ext (Int.mul_ediv_cancel' (Int.gcd_dvd_left c d))
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right c d))

/-- The first coordinate indexes the positive gcd as `n + 1`. -/
def decompose : ℕ × Prim ≃ Nonzero :=
  Equiv.ofBijective (fun p => ⟨scale p, scale_ne_zero p⟩) (by
    constructor
    · exact fun _ _ h => scale_injective (congrArg Subtype.val h)
    · rintro ⟨v,hv⟩
      obtain ⟨p,hp⟩ := scale_hits hv
      exact ⟨p,Subtype.ext hp⟩)

def kernel (z : ℍ) (v : Row) : ℝ :=
  z.im^2 / Complex.normSq ((v.1 : ℂ) * z + (v.2 : ℂ))^2

@[simp] lemma kernel_zero (z : ℍ) : kernel z 0 = 0 := by simp [kernel]

/-- Full Epstein series. The origin contributes zero by `kernel_zero`. -/
def epstein (z : ℍ) : ℝ := ∑' v, kernel z v

def zeta (s : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^s

lemma zeta_two : zeta 2 = π^2/6 := hasSum_zeta_two.tsum_eq
lemma zeta_four : zeta 4 = π^4/90 := hasSum_zeta_four.tsum_eq

lemma signed_primitive (z : ℍ) : HasSum (fun v : Prim => kernel z v.val) (2 * E z) := by
  have hs : Summable (total z) := by
    by_contra hf
    have hp : 3/4 ≤ E z := floor_bound (pr z)
    rw [E,tsum_eq_zero_of_not_summable hf] at hp
    norm_num at hp
  have hsum : HasSum (total z) (2 * E z) := by
    rw [E, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact hs.hasSum
  have hz : ∀ v ∉ range (Subtype.val : Prim → Row), total z v = 0 := by
    intro v hv
    have hc : ¬ IsCoprime v.1 v.2 := fun h => hv ⟨⟨v,h⟩,rfl⟩
    simp [total,hc]
  have hp := (Subtype.val_injective.hasSum_iff hz).mpr hsum
  convert hp using 1
  funext v
  simp [kernel,total,v.property]

def fourth (n : ℕ) : ℝ := 1 / (↑(n+1) : ℝ)^4

lemma hasSum_fourth : HasSum fourth (zeta 4) := by
  rw [zeta_four]
  unfold fourth
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four

lemma kernel_scale (z : ℍ) (p : ℕ × Prim) :
    kernel z (scale p) = fourth p.1 * kernel z p.2.val := by
  unfold kernel scale fourth
  dsimp only
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_add,
    Complex.normSq_mul, Complex.normSq_natCast, mul_pow]
  rw [div_mul_div_comm, one_mul]
  ring_nf

theorem unrestricted_nonzero (z : ℍ) :
    HasSum (fun v : Nonzero => kernel z v.val) (2 * zeta 4 * E z) := by
  rw [← decompose.hasSum_iff, mul_comm 2 _, mul_assoc]
  have s := signed_primitive z
  have h := hasSum_fourth.mul s (hasSum_fourth.summable.mul_of_nonneg s.summable
    (by intro n; change 0 ≤ fourth n; unfold fourth; positivity)
    (by intro v; change 0 ≤ kernel z v.val; unfold kernel; positivity))
  convert h using 1
  funext p
  exact kernel_scale z p

theorem unrestricted (z : ℍ) :
    HasSum (kernel z) (2 * zeta 4 * E z) := by
  have hz : ∀ v ∉ range (Subtype.val : Nonzero → Row), kernel z v = 0 := by
    intro v hv
    by_cases h : v = 0
    · rw [h,kernel_zero]
    · exact (hv ⟨⟨v,h⟩,rfl⟩).elim
  exact (Subtype.val_injective.hasSum_iff hz).mp (unrestricted_nonzero z)

theorem epstein_eq (z : ℍ) : epstein z = 2 * zeta 4 * E z :=
  (unrestricted z).tsum_eq

end Fill.Surface.Rankin
