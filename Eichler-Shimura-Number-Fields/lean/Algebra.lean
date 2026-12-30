import Mathlib

/-! Algebraic and numerical steps of the argument, independent of gln. -/

set_option autoImplicit false
open Module
namespace NumberFieldES.Linear

/-- The action on any component of the Lie algebra splits the simple algebra
as soon as the two dimensions agree with the index. -/
theorem component {L R U : Type*} [Field L] [Ring R] [IsSimpleRing R]
    [Algebra L R] [FiniteDimensional L R] [AddCommGroup U] [Module L U]
    [FiniteDimensional L U] {d : ℕ} (hd : 0 < d) (hU : finrank L U = d)
    (hr : finrank L R = d ^ 2) (act : R →ₐ[L] Module.End L U) :
    Function.Bijective act ∧ Nonempty (R ≃ₐ[L] Module.End L U) := by
  let _ : Nontrivial U := (Module.finrank_pos_iff (R := L)).mp (hU.symm ▸ hd)
  have hi : Function.Injective act := act.toRingHom.injective
  have heq : finrank L R = finrank L (U →ₗ[L] U) := by
    rw [hr, Module.finrank_linearMap, hU, pow_two]
  have hs : Function.Surjective act :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
      (f := act.toLinearMap)).mp hi
  exact ⟨⟨hi, hs⟩, ⟨AlgEquiv.ofBijective act ⟨hi, hs⟩⟩⟩

/-- A quaternion division algebra of rational dimension 4g cannot act
on a nonzero rational vector space of dimension at most 2g. -/
theorem torus_zero {D X : Type*} [DivisionRing D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X]
    [Module D X] [IsScalarTower ℚ D X]
    {g : ℕ} (hd : finrank ℚ D = 4 * g) (hx : finrank ℚ X ≤ 2 * g) :
    finrank ℚ X = 0 := by
  have h := Module.finrank_mul_finrank ℚ D X
  rw [hd] at h
  by_cases h0 : finrank D X = 0
  · rw [h0, mul_zero] at h
    exact h.symm
  have hh := Nat.le_mul_of_pos_right (4 * g) (Nat.pos_of_ne_zero h0)
  omega

/-- If two elements of determinant one have the Cayley--Hamilton relation
and anticommute, each has trace zero and square -1. -/
theorem anti_square {L R : Type*} [Field L] [CharZero L] [Ring R] [Nontrivial R]
    [Algebra L R] (x y : R) (hx : IsUnit x) (hy : IsUnit y)
    (hxy : x * y = -(y * x)) (t : L)
    (h : x * x + 1 = t • x) : t = 0 ∧ x * x = -1 := by
  have he : (t • x) * y = y * (t • x) := by
    rw [← h, add_mul, mul_add, one_mul, mul_one, mul_assoc, hxy, mul_neg,
        ← mul_assoc, hxy, neg_mul, neg_neg, mul_assoc]
  rw [smul_mul_assoc, mul_smul_comm, hxy, smul_neg] at he
  have hz : t • (y * x) = 0 := by
    have h2 : (2 : L) • (t • (y * x)) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have ht := (smul_eq_zero.mp hz).resolve_right (hy.mul hx).ne_zero
  rw [ht, zero_smul] at h
  exact ⟨ht, eq_neg_of_add_eq_zero_left h⟩

/-- If Frobenius interchanges the two inertia lines, the quadratic
relation for Frobenius forces its trace to vanish. The element z in
this statement is the difference of the inertia generator and its inverse. -/
theorem swapping_square {L R : Type*} [Field L] [CharZero L] [Ring R]
    [Algebra L R] (y z : R) (hy : IsUnit y) (hz : z ≠ 0)
    (hs : y * z = -(z * y)) (t q : L)
    (h : y * y + algebraMap L R q = t • y) :
    t = 0 ∧ y * y = -algebraMap L R q := by
  have he : (t • y) * z = z * (t • y) := by
    rw [← h, add_mul, mul_add, Algebra.commutes q z, mul_assoc, hs, mul_neg,
        ← mul_assoc, hs, neg_mul, neg_neg, mul_assoc]
  rw [smul_mul_assoc, mul_smul_comm, hs, smul_neg] at he
  have hn : z * y ≠ 0 := by
    intro e
    apply hz
    exact hy.mul_left_inj.mp (e.trans (zero_mul y).symm)
  have h0 : t • (z * y) = 0 := by
    have h2 : (2 : L) • (t • (z * y)) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have ht := (smul_eq_zero.mp h0).resolve_right hn
  rw [ht, zero_smul] at h
  exact ⟨ht, eq_neg_of_add_eq_zero_left h⟩

/-- The two local Brauer invariants agree modulo one after doubling
their representatives. Here 2h is the cyclotomic residue order. -/
theorem local_parity {f h : ℕ} (hc : f % (2 * h) = h) : f % 2 = h % 2 := by
  have hh := Nat.mod_mod_of_dvd f (dvd_mul_right 2 h)
  rwa [hc, eq_comm] at hh

/-- The transfer through the extra cover at level 11 and the prime 23
would give more points than the Weil bound allows. -/
theorem transfer_bound : (1 + Real.sqrt 23) ^ 4 < (1 + 22 + 23 : ℝ) ^ 2 := by
  have h : Real.sqrt 23 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  calc
    _ < (1 + 5 : ℝ) ^ 4 := by gcongr
    _ < _ := by norm_num

end NumberFieldES.Linear

#print axioms NumberFieldES.Linear.component
#print axioms NumberFieldES.Linear.torus_zero
#print axioms NumberFieldES.Linear.anti_square
#print axioms NumberFieldES.Linear.swapping_square
#print axioms NumberFieldES.Linear.local_parity
#print axioms NumberFieldES.Linear.transfer_bound
