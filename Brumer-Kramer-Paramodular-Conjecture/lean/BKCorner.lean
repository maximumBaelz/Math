import Mathlib

set_option autoImplicit false

open Matrix

namespace BrumerKramer.Corner

variable {K : Type*} [Field K] [CharZero K]

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

def q (X : M K) : K := (X ^ 2).trace / 2
def r (X Y : M K) : K := (X * Y).trace / 2
def z (X Y : M K) : M K := X * Y - r X Y • (1 : M K)

omit [CharZero K] in
private theorem entry (X : M K) (hx : X.trace = 0) : X 1 1 = -X 0 0 := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa [Matrix.trace, Fin.sum_univ_two] using hx

theorem square (X : M K) (hx : X.trace = 0) : X ^ 2 = q X • (1 : M K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q, pow_two, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, entry X hx] <;> ring

theorem anticommutator (X Y : M K) (hx : X.trace = 0) (hy : Y.trace = 0) :
    X * Y + Y * X = (2 * r X Y) • (1 : M K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, entry X hx, entry Y hy] <;> ring

theorem trace_z (X Y : M K) : (z X Y).trace = 0 := by
  simp [z, r]

theorem square_z (X Y : M K) (hx : X.trace = 0) (hy : Y.trace = 0) :
    z X Y ^ 2 = (r X Y ^ 2 - q X * q Y) • (1 : M K) := by
  rw [square _ (trace_z X Y)]
  congr 1
  simp [q, z, pow_two, r, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, entry X hx, entry Y hy]
  ring

theorem anticommute (X Y : M K) (hx : X.trace = 0) (hy : Y.trace = 0) :
    X * z X Y = -(z X Y * X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z, r, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, entry X hx, entry Y hy] <;> ring

/-- If X and Y span a nondegenerate plane for the trace form, then the identity, X, Y, and z X Y are independent. -/
theorem independent (X Y : M K) (hx : X.trace = 0) (hy : Y.trace = 0)
    (hd : r X Y ^ 2 - q X * q Y ≠ 0) :
    LinearIndependent K ![(1 : M K), X, Y, z X Y] := by
  have tx : (X * z X Y).trace = 0 := by
    rw [z, mul_sub, ← mul_assoc, ← pow_two, square X hx, Matrix.smul_mul, one_mul,
      Matrix.mul_smul, mul_one, trace_sub, trace_smul, trace_smul, hx, hy]
    simp
  have ty : (Y * z X Y).trace = 0 := by
    rw [trace_mul_comm, z, sub_mul, mul_assoc, ← pow_two, square Y hy, Matrix.mul_smul,
      mul_one, Matrix.smul_mul, one_mul, trace_sub, trace_smul, trace_smul, hx, hy]
    simp
  have txx : (X * X).trace = 2 * q X := by unfold q; rw [pow_two]; ring
  have tyy : (Y * Y).trace = 2 * q Y := by unfold q; rw [pow_two]; ring
  have txy : (X * Y).trace = 2 * r X Y := by unfold r; ring
  have tzz : (z X Y * z X Y).trace = (r X Y ^ 2 - q X * q Y) * 2 := by
    rw [← pow_two, square_z X Y hx hy, trace_smul, trace_one, smul_eq_mul]
    norm_num
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  change c 0 • (1 : M K) + c 1 • X + c 2 • Y + c 3 • z X Y = 0 at hc
  have eq (A : M K) : c 0 * A.trace + c 1 * (A * X).trace + c 2 * (A * Y).trace +
      c 3 * (A * z X Y).trace = 0 := by
    have h := congrArg (fun B : M K => (A * B).trace) hc
    simpa only [mul_add, Matrix.mul_smul, mul_one, trace_add, trace_smul, smul_eq_mul,
      mul_zero, trace_zero] using h
  have c0 : c 0 = 0 := by
    have h := eq 1
    norm_num [hx, hy, trace_z] at h
    exact h
  have a := eq X
  have b := eq Y
  have d := eq (z X Y)
  rw [trace_mul_comm Y X] at b
  rw [trace_mul_comm (z X Y) X, trace_mul_comm (z X Y) Y] at d
  simp only [c0, zero_mul, zero_add, tx, ty, mul_zero, add_zero, txx, tyy, txy, tzz] at a b d
  have c1 : c 1 = 0 := by
    apply (mul_eq_zero.mp (show c 1 * (r X Y ^ 2 - q X * q Y) = 0 by
      linear_combination (r X Y / 2) * b - (q Y / 2) * a)).resolve_right hd
  have c2 : c 2 = 0 := by
    apply (mul_eq_zero.mp (show c 2 * (r X Y ^ 2 - q X * q Y) = 0 by
      linear_combination (r X Y / 2) * a - (q X / 2) * b)).resolve_right hd
  have c3 : c 3 = 0 := (mul_eq_zero.mp d).resolve_right (mul_ne_zero hd two_ne_zero)
  intro i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3

#print axioms square
#print axioms anticommutator
#print axioms square_z
#print axioms anticommute
#print axioms independent

end BrumerKramer.Corner
