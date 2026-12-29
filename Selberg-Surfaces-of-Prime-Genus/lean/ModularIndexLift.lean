import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option autoImplicit false
noncomputable section
open Matrix CongruenceSubgroup
open scoped MatrixGroups
namespace Fill.Surface

abbrev reduction (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  SpecialLinearGroup.map (Int.castRingHom _)

namespace SLCount

/-- A primitive pair is a row whose entries generate the unit ideal. -/
abbrev Primitive (R : Type) [CommRing R] := { r : R × R // IsCoprime r.1 r.2 }

variable {R : Type} [CommRing R]

lemma det_eq (M : SL(2, R)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  simpa only [det_fin_two] using M.det_coe

def first (M : SL(2, R)) : Primitive R :=
  ⟨(M 0 0, M 0 1), M 1 1, -M 1 0, by
    change M 1 1 * M 0 0 + -M 1 0 * M 0 1 = 1
    linear_combination det_eq M⟩

lemma complete (r : Primitive R) : ∃ M : SL(2, R), first M = r := by
  rcases r with ⟨⟨a, b⟩, h⟩
  obtain ⟨u, v, he⟩ := (show IsCoprime a b from h)
  refine ⟨⟨!![a, b; -v, u], ?_⟩, rfl⟩
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
  linear_combination he

/-- Vary only the second row by a scalar multiple of the first. -/
def shift (M : SL(2, R)) (t : R) : SL(2, R) :=
  ⟨!![M 0 0, M 0 1; M 1 0 + t*M 0 0, M 1 1 + t*M 0 1], by
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
    linear_combination det_eq M⟩

def param (M P : SL(2, R)) : R := P 1 0 * M 1 1 - P 1 1 * M 1 0

lemma param_shift (M : SL(2, R)) (t : R) : param M (shift M t) = t := by
  simp only [param, shift, of_apply, cons_val_zero, cons_val_one]
  linear_combination t * det_eq M

lemma shift_param {M P : SL(2, R)} (he : first M = first P) :
    shift M (param M P) = P := by
  have ha : M 0 0 = P 0 0 := congrArg (fun r => r.val.1) he
  have hb : M 0 1 = P 0 1 := congrArg (fun r => r.val.2) he
  have hd := det_eq M
  rw [ha, hb] at hd
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, param, ha, hb]
  · linear_combination P 1 0 * hd - M 1 0 * det_eq P
  · linear_combination P 1 1 * hd - M 1 1 * det_eq P

/-- Every primitive first row has exactly one copy of the coefficient
ring as its space of completions, including over rings with zero divisors. -/
def matrixEquiv (R : Type) [CommRing R] : SL(2, R) ≃ Primitive R × R := by
  choose s hs using (complete (R := R))
  refine { toFun := fun M => (first M, param (s (first M)) M)
           invFun := fun p => shift (s p.1) p.2
           left_inv := fun M => shift_param (hs (first M))
           right_inv := ?_ }
  rintro ⟨r, t⟩
  change (first (s r), param (s (first (s r))) (shift (s r) t)) = (r,t)
  rw [hs, param_shift]

/-- First take a positive lift A of a. Modulo gcd(A,N), the second
entry b is a unit. Lift this unit to modulus A and use the generalized
Chinese remainder theorem to preserve the prescribed class modulo N. -/
lemma primitive_lift {N : ℕ} (hn : 0 < N) {a b : ZMod N} (h : IsCoprime a b) :
    ∃ A B : ℕ, (A : ZMod N) = a ∧ (B : ZMod N) = b ∧ Nat.Coprime A B := by
  have : NeZero N := ⟨hn.ne'⟩
  let A := a.val + N
  let d := A.gcd N
  have : NeZero A := ⟨(Nat.add_pos_right _ hn).ne'⟩
  have ha : (A : ZMod N) = a := by simp [A]
  have hdA : d ∣ A := Nat.gcd_dvd_left _ _
  have hdN : d ∣ N := Nat.gcd_dvd_right _ _
  have hu : IsUnit (b.val : ZMod d) := by
    have h' := h.map (ZMod.castHom hdN (ZMod d))
    rw [← ha, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdA, isCoprime_zero_left,
      ZMod.castHom_apply, ZMod.cast_eq_val] at h'
    exact h'
  obtain ⟨u, he⟩ := ZMod.unitsMap_surjective hdA hu.unit
  have hc : (u : ZMod A).val ≡ b.val [MOD A.gcd N] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ d).mp
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val hdA u, he, hu.unit_spec]
  obtain ⟨B, huB, hb⟩ := Nat.chineseRemainder' hc
  refine ⟨A, B, ha, ?_, ?_⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ N).mpr hb, ZMod.natCast_zmod_val]
  · rw [Nat.coprime_comm, ← ZMod.isUnit_iff_coprime,
      (ZMod.natCast_eq_natCast_iff _ _ A).mpr huB, ZMod.natCast_zmod_val]
    exact u.isUnit

lemma shift_reduction (N : ℕ) (M : SL(2, ℤ)) (t : ℤ) :
    reduction N (shift M t) = shift (reduction N M) t := by
  apply SpecialLinearGroup.ext
  intro i j
  change (shift M t i j : ZMod N) = _
  fin_cases i <;> fin_cases j <;> simp [reduction, shift]

end SLCount

open SLCount

theorem reduction_surjective {N : ℕ} (hn : 0 < N) :
    Function.Surjective (reduction N) := by
  intro P
  obtain ⟨A, B, ha, hb, h⟩ := primitive_lift hn (first P).property
  obtain ⟨M, he⟩ := complete (R := ℤ) ⟨(A,B), h.cast⟩
  have he' : first (reduction N M) = first P := by
    have hm₀ : M 0 0 = (A:ℤ) := congrArg (fun r => r.val.1) he
    have hm₁ : M 0 1 = (B:ℤ) := congrArg (fun r => r.val.2) he
    apply Subtype.ext
    change ((M 0 0 : ZMod N), (M 0 1 : ZMod N)) = _
    rw [hm₀, hm₁, Int.cast_natCast, Int.cast_natCast, ha, hb]
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (param (reduction N M) P)
  exact ⟨shift M t, by rw [shift_reduction, ht, shift_param he']⟩

theorem gamma_index_card {N : ℕ} (hn : 0 < N) :
    (Gamma N).index = Nat.card SL(2, ZMod N) :=
  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (reduction N)
    (reduction_surjective hn)).toEquiv

theorem gamma_index_primitive {N : ℕ} (hn : 0 < N) :
    (Gamma N).index = Nat.card (Primitive (ZMod N)) * N := by
  rw [gamma_index_card hn, Nat.card_congr (matrixEquiv _), Nat.card_prod, Nat.card_zmod]

end Fill.Surface
