import OrthogonalTracePair

/-! The trace vanishes precisely when it pairs to zero against lower-level tests. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.NewTrace

open MeasureTheory UpperHalfPlane CongruenceSubgroup Fill.Surface Filter
open scoped ComplexConjugate
variable {q r : ℕ} {s : Option (Fin q) → Modular} {F : ℍ → ℂ}

/-- Vanishing of the squared norm implies pointwise vanishing on the full plane. -/
private theorem petersson_zero (hN : 2 < q*r) (hh : LevelTest r F)
    (he : petersson (q*r) F F = 0) (z : ℍ) : F z = 0 := by
  let : NeZero (q*r) := ⟨by omega⟩
  by_contra hz
  have hp := modular_support_pos hN hh.cont (hh.principal (dvd_mul_left r q)) hz
  obtain ⟨B,hB⟩ := hh.bound
  have hi : Integrable (fun x => ‖F x‖^2) (area (q*r)) := by
    refine Integrable.of_bound (hh.cont.norm.pow 2).aestronglyMeasurable (B^2) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) _
  have hs : Function.support (fun x => ‖F x‖^2) = Function.support F := by
    ext x
    simp [Function.mem_support]
  have hpos : 0 < ∫ x, ‖F x‖^2 ∂area (q*r) := by
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi, hs]
    exact hp
  simp only [petersson, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal, Complex.ofReal_eq_zero] at he
  exact hpos.ne' he

theorem trace_zero_of_pairing (hN : 2 < q*r) (hs : Representatives q r s)
    (hf : LevelTest (q*r) F) (he : petersson (q*r) F (traceSum s F) = 0)
    (z : ℍ) : traceSum s F z = 0 := by
  have ht := trace_level_test hs hf
  apply petersson_zero hN ht _ z
  rw [petersson_trace hN hs hf ht, he, mul_zero]

theorem kernel_of_orthogonal (hN : 2 < q*r) (hf : LevelTest (q*r) F)
    (ho : OldOrthogonal q r F) : Kernel q r F :=
  fun _ hs => trace_zero_of_pairing hN hs hf (ho _ (trace_level_test hs hf))

theorem orthogonal_of_kernel (hN : 2 < q*r) (hs : Representatives q r s)
    (hf : LevelTest (q*r) F) (hk : Kernel q r F) : OldOrthogonal q r F := by
  intro H hh
  have ht : traceSum s F = 0 := funext (hk s hs)
  have he := petersson_trace hN hs hf hh
  rw [ht, show petersson (q*r) 0 H = 0 by simp [petersson]] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Selberg.NewTrace
