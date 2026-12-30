import Mathlib
/-! A rank-two Frobenius trace obstruction to nonzero monodromy. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Matrix
namespace NumberFieldES.Linear
variable {K : Type} [Field K]

private theorem ch2 (A : Matrix (Fin 2) (Fin 2) K) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- With the geometric convention, N A = q A N. Nonzero N forces
the eigenvalue ratio q, expressed without choosing eigenvalues. -/
theorem trace_constraint (A N : Matrix (Fin 2) (Fin 2) K) (q : K)
    (hq : q ≠ 1) (hd : A.det ≠ 0) (hm : N * A = q • (A * N)) (hn : N ≠ 0) :
    q * A.trace ^ 2 = (q + 1)^2 * A.det := by
  let t := A.trace
  let d := A.det
  have hA : A * (A * N) = t • (A * N) - d • N := by
    rw [← Matrix.mul_assoc, ch2, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul]
  have h2 : t • (q • (A * N)) - d • N = q • (q • (t • (A * N) - d • N)) := by
    calc
      _ = N * (A * A) := by
        rw [ch2, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, hm]
      _ = _ := by
        rw [← Matrix.mul_assoc, hm, Matrix.smul_mul, Matrix.mul_assoc, hm, Matrix.mul_smul, hA]
  have h1 : (q * t) • (A * N) = ((q + 1) * d) • N := by
    apply sub_eq_zero.mp
    have h : (q - 1) • ((q * t) • (A * N) - ((q + 1) * d) • N) =
        q • (q • (t • (A * N) - d • N)) - (t • (q • (A * N)) - d • N) := by module
    rw [← h2, sub_self] at h
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hq)
  have h3 := congrArg (fun X => A * X) h1
  rw [Matrix.mul_smul, Matrix.mul_smul, hA] at h3
  have h4 : t • N = (q + 1) • (A * N) := by
    apply smul_right_injective _ hd
    calc
      d • (t • N) = t • (((q + 1) * d) • N) - (q * t) • (d • N) := by module
      _ = (q * t) • (t • (A * N) - d • N) := by rw [← h1]; module
      _ = _ := h3.trans (by module)
  apply smul_left_injective K hn
  change (q * t^2) • N = ((q + 1)^2 * d) • N
  calc
    _ = (q * t) • (t • N) := by module
    _ = (q + 1) • ((q * t) • (A * N)) := by rw [h4]; module
    _ = _ := by rw [h1]; module

end NumberFieldES.Linear
#print axioms NumberFieldES.Linear.trace_constraint