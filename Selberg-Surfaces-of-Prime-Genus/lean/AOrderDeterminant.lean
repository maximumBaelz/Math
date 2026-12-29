import AOrderUnits

/-! The real splitting takes the reduced trace and norm to trace and determinant. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
open Matrix
open scoped MatrixGroups

variable {a b : ℚ} (σ : Splitting a b)

private theorem matrix_norm_trace (x : M₂) (t n : ℝ)
    (h : (algebraMap ℝ M₂ t - x) * x = algebraMap ℝ M₂ n)
    (hs : ∀ c : ℝ, x = algebraMap ℝ M₂ c → t = 2 * c) :
    x.trace = t ∧ x.det = n := by
  have h₀ := congr_fun₂ h 0 0
  have h₁ := congr_fun₂ h 0 1
  have h₂ := congr_fun₂ h 1 0
  have h₃ := congr_fun₂ h 1 1
  simp [algebraMap_eq_diagonal, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂ h₃
  have ht : t = x 0 0 + x 1 1 := by
    by_contra hn
    have hz : t - (x 0 0 + x 1 1) ≠ 0 := sub_ne_zero.mpr hn
    have hb : x 0 1 = 0 := (mul_eq_zero.mp
      (show (t - (x 0 0 + x 1 1)) * x 0 1 = 0 by linarith)).resolve_left hz
    have hc : x 1 0 = 0 := (mul_eq_zero.mp
      (show (t - (x 0 0 + x 1 1)) * x 1 0 = 0 by linarith)).resolve_left hz
    have hd : x 1 1 = x 0 0 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t - (x 0 0 + x 1 1)) * (x 1 1 - x 0 0) = 0 by linarith)).resolve_left hz)
    have he : x = algebraMap ℝ M₂ (x 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [algebraMap_eq_diagonal, hb, hc, hd, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    exact hn (by rw [hs _ he, hd, two_mul])
  rw [trace_fin_two, det_fin_two]
  rw [ht] at h₀
  exact ⟨ht.symm, by linarith⟩

/-- A splitting identifies both coefficients of the reduced characteristic
    polynomial, including the scalar case where annihilation alone is ambiguous. -/
theorem realRep_invariants (u : Rational a b) :
    (realRep σ u).trace = ((2 * u.re : ℚ) : ℝ) ∧
    (realRep σ u).det = ((star u * u).re : ℝ) := by
  apply matrix_norm_trace
  · rw [← realRep_scalar, ← realRep_scalar, ← add_conjugate, map_add,
      add_sub_cancel_left, ← map_mul]
    exact congrArg (realRep σ) (QuaternionAlgebra.star_mul_eq_coe u)
  · intro c hc
    have h : extend ℝ u = algebraMap ℝ (Extended ℝ a b) c := by
      apply σ.injective
      rw [σ.commutes]
      exact hc
    have e : (u.re : ℝ) = c := congrArg QuaternionAlgebra.re h
    simp [e]

theorem realRep_norm_one (u : Rational a b) :
    (realRep σ u).det = 1 ↔ star u * u = 1 := by
  rw [(realRep_invariants σ u).2]
  constructor
  · intro h
    have e : (star u * u).re = 1 := by exact_mod_cast h
    rw [QuaternionAlgebra.star_mul_eq_coe, e]
    rfl
  · intro h
    rw [h]
    simp

/-- Thus every norm-one element really does give a determinant-one matrix. -/
def normOneMatrix (u : Rational a b) (hu : star u * u = 1) : SL(2, ℝ) :=
  ⟨realRep σ u, (realRep_norm_one σ u).mpr hu⟩

theorem normOneMatrix_mem {O : Subalgebra ℤ (Rational a b)} (hO : Module.Finite ℤ O)
    {u : Rational a b} (hu : star u * u = 1) :
    normOneMatrix σ u hu ∈ unitMatrices σ O hO ↔ u ∈ O := by
  rw [unitMatrices_realizes]
  refine ⟨?_, fun hm => ⟨u, hm, hu, rfl⟩⟩
  rintro ⟨v, hv, _, e⟩
  have he : v = u := realRep_injective σ e
  exact he ▸ hv

end Selberg.QuaternionOrder
