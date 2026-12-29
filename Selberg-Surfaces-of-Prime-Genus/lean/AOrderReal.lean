import AOrderAlgebra

/-! Real splitting, conjugate elements, and ordinary matrix traces. -/

set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
open Matrix UpperHalfPlane
open scoped MatrixGroups

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℝ
abbrev Splitting (a b : ℚ) := Extended ℝ a b ≃ₐ[ℝ] M₂

variable {a b : ℚ} (σ : Splitting a b)

/-- The matrix representation induced by a split real place. -/
def realRep : Rational a b →+* M₂ := σ.toRingHom.comp (extend ℝ)

theorem realRep_injective : Function.Injective (realRep σ) :=
  σ.injective.comp (extend_injective ℝ)

theorem realRep_scalar (c : ℚ) :
    realRep σ (algebraMap ℚ (Rational a b) c) = algebraMap ℝ M₂ (c : ℝ) := by
  change σ (extend ℝ _) = _
  rw [extend_scalar, σ.commutes]

/-- The norm-one condition identifies conjugation with inversion. -/
theorem realRep_conjugate (u : Rational a b) (hu : star u * u = 1)
    (g : SL(2, ℝ)) (hg : realRep σ u = g.val) :
    realRep σ (star u) = (g⁻¹).val := by
  have h : realRep σ (star u) * g.val = 1 := by
    rw [← hg, ← map_mul, hu, map_one]
  calc
    _ = realRep σ (star u) * (g.val * (g⁻¹).val) := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

/-- In SL₂ the trace agrees with the (0,0)-entry of g + g⁻¹. -/
theorem trace_eq_sum_inv (g : SL(2, ℝ)) :
    (SpecialLinearGroup.mapGL ℝ g).val.trace = (g.val + (g⁻¹).val) 0 0 := by
  change g.val.trace = _
  rw [trace_fin_two, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

/-- Real matrix trace and rational reduced trace agree. -/
theorem real_trace (u : Rational a b) (hu : star u * u = 1)
    (g : SL(2, ℝ)) (hg : realRep σ u = g.val) :
    (SpecialLinearGroup.mapGL ℝ g).val.trace = ((2 * u.re : ℚ) : ℝ) := by
  rw [trace_eq_sum_inv, ← realRep_conjugate σ u hu g hg, ← hg, ← map_add,
    add_conjugate, realRep_scalar]
  simp [Matrix.algebraMap_eq_diagonal]

theorem scalar_fixed (g : SL(2, ℝ)) (c : ℚ)
    (hg : realRep σ (algebraMap ℚ (Rational a b) c) = g.val) (z : ℍ) :
    g • z = z := by
  have h : SpecialLinearGroup.mapGL ℝ g ∈ Subgroup.center _ := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Units.ext
    change y.val * g.val = g.val * y.val
    rw [← hg, realRep_scalar]
    exact (Algebra.commutes _ _).symm
  exact forall_smul_eq_self_iff_mem_center.mpr h z

/-- A genuinely moving element is nonscalar over *every* completion. -/
theorem moving_nonscalar (u : Rational a b) (g : SL(2, ℝ)) (hg : realRep σ u = g.val)
    (z : ℍ) (hmove : g • z ≠ z) (K : Type) [Field K] [CharZero K] (x : K) :
    extend K u ≠ algebraMap K (Extended K a b) x := by
  intro h
  apply hmove
  apply scalar_fixed σ g u.re _ z
  rw [← scalar_descends K x h]
  exact hg

/-- Exact equality with the image of the norm-one elements of an order. -/
def Realizes (O : Subalgebra ℤ (Rational a b)) (Γ : Lattice) : Prop :=
  ∀ g : SL(2, ℝ), g ∈ Γ ↔
    ∃ u : Rational a b, u ∈ O ∧ star u * u = 1 ∧ realRep σ u = g.val

/-- Inverse closure of Γ and faithfulness of the splitting show that
the conjugate also lies in O. -/
theorem trace_lift {O : Subalgebra ℤ (Rational a b)} (hO : Module.Finite ℤ O)
    {Γ : Lattice} (hΓ : Realizes σ O Γ) (g : SL(2, ℝ)) (hg : g ∈ Γ) :
    ∃ (u : Rational a b) (t : ℤ), u ∈ O ∧ star u * u = 1 ∧ realRep σ u = g.val ∧
      (t : ℚ) = 2 * u.re ∧ (SpecialLinearGroup.mapGL ℝ g).val.trace = (t : ℝ) := by
  obtain ⟨u, hmem, hu, e⟩ := (hΓ g).mp hg
  obtain ⟨v, hv, _, ev⟩ := (hΓ g⁻¹).mp (Γ.inv_mem hg)
  have hvu : star u = v :=
    realRep_injective σ ((realRep_conjugate σ u hu g e).trans ev.symm)
  obtain ⟨t, ht⟩ := integral_reduced_trace hO u hmem (hvu.symm ▸ hv)
  exact ⟨u, t, hmem, hu, e, ht, by rw [real_trace σ u hu g e, ← ht, Rat.cast_intCast]⟩

end Selberg.QuaternionOrder

