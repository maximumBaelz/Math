import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped TensorProduct Classical
namespace NumberFieldES.Lie.Rationalize

variable (A : Type) [Ring A]
abbrev RatRing := ℚ ⊗[ℤ] A
def emb : A →ₐ[ℤ] RatRing A := Algebra.TensorProduct.includeRight

theorem injective [Module.Flat ℤ A] : Function.Injective (emb A) :=
  Algebra.TensorProduct.includeRight_injective (by
    intro x y h
    change (x : ℚ) = (y : ℚ) at h
    exact Int.cast_injective h)

theorem clear (x : RatRing A) : ∃ (n : ℕ) (a : A), n ≠ 0 ∧ emb A a = n • x := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨q.den, q.num • a, q.den_nz, ?_⟩
    change (1 : ℚ) ⊗ₜ[ℤ] (q.num • a) = _
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul']
    apply congrArg (fun u : ℚ => u ⊗ₜ[ℤ] a)
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm]
    exact (div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q)
  | add x y hx hy =>
    obtain ⟨n, a, hn, ha⟩ := hx
    obtain ⟨m, b, hm, hb⟩ := hy
    refine ⟨n * m, m • a + n • b, Nat.mul_ne_zero hn hm, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, ha, hb, smul_add, ← mul_smul, ← mul_smul, Nat.mul_comm m n]

theorem cancel {n : ℕ} (hn : n ≠ 0) {x y : RatRing A} (h : n • x = n • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact smul_right_injective (RatRing A) (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0) h

theorem domain [IsDomain A] [Module.Flat ℤ A] : IsDomain (RatRing A) := by
  have : Nontrivial (RatRing A) := (injective A).nontrivial
  have : NoZeroDivisors (RatRing A) := by
    constructor
    intro x y h
    obtain ⟨n, a, hn, ha⟩ := clear A x
    obtain ⟨m, b, hm, hb⟩ := clear A y
    have hab : a * b = 0 := by
      apply injective
      rw [map_mul, map_zero, ha, hb, smul_mul_assoc, mul_smul_comm, h, smul_zero, smul_zero]
    rcases mul_eq_zero.mp hab with h | h
    · left
      apply cancel A hn
      rw [← ha, h, map_zero, smul_zero]
    · right
      apply cancel A hm
      rw [← hb, h, map_zero, smul_zero]
  exact NoZeroDivisors.to_isDomain _

/-- The rationalized integral centre maps to the centre of the rationalization. -/
abbrev Z := Subalgebra.center ℤ A
def centreMap : RatRing (Z A) →ₐ[ℚ] RatRing A :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (Z A).val

theorem centreMap_emb (e : Z A) :
    centreMap A (emb (Z A) e) = emb A e.val := rfl

theorem centreMap_central (z : RatRing (Z A)) (x : RatRing A) :
    centreMap A z * x = x * centreMap A z := by
  obtain ⟨n, a, hn, ha⟩ := clear (Z A) z
  obtain ⟨m, b, hm, hb⟩ := clear A x
  apply cancel A hn
  apply cancel A hm
  rw [← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, ← ha, centreMap_emb,
    ← mul_smul_comm, ← smul_mul_assoc, ← hb, ← map_nsmul, ← ha, centreMap_emb, ← map_mul, ← map_mul]
  exact congrArg (emb A) ((Subalgebra.mem_center_iff.mp a.property) b).symm
end NumberFieldES.Lie.Rationalize
#print axioms NumberFieldES.Lie.Rationalize.domain
#print axioms NumberFieldES.Lie.Rationalize.centreMap_central