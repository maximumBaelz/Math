import QBlock02
import ESWild02

/-! Torsion, traces, and the real cyclotomic parameter on a faithful block. -/
set_option autoImplicit false
open Module Matrix
noncomputable section
namespace NumberFieldES.Block

variable {Γ Ω : Type*} [Group Γ] [Finite Γ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω]

/-- A nonzero eigenmatrix for left multiplication has a primitive eigenvalue.
Fixed vectors for a finite SL₂ element already force that element to be one. -/
theorem primitive_trace (ρ : Γ →* Mat Ω) (hi : Function.Injective ρ)
    (hd : ∀ x, (ρ x).det = 1) (x : Γ) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ (orderOf x) ∧ (ρ x).trace = ζ + ζ⁻¹ := by
  obtain ⟨ζ,hζ⟩ := Module.End.exists_eigenvalue (Algebra.lmul Ω (Mat Ω) (ρ x))
  obtain ⟨Z, hZ⟩ := hζ.exists_hasEigenvector
  have hn : Z ≠ 0 := hZ.2
  have hp (k : ℕ) : ρ (x ^ k) * Z = ζ ^ k • Z := by
    rw [map_pow]
    change Algebra.lmul Ω (Mat Ω) (ρ x ^ k) Z = _
    rw [map_pow]
    exact hZ.pow_apply k
  have hr : IsPrimitiveRoot ζ (orderOf x) := by
    constructor
    · apply smul_left_injective Ω hn
      dsimp only
      rw [← hp, pow_orderOf_eq_one, map_one, one_mul, one_smul]
    intro k hk
    have hz := hp k
    rw [hk, one_smul] at hz
    exact orderOf_dvd_of_pow_eq_one ((ESWild.fixed_matrix ρ hi hd hz).resolve_right hn)
  refine ⟨ζ, hr, ?_⟩
  have hz := hr.ne_zero (orderOf_pos x).ne'
  have h1 : ρ x * Z = ζ • Z := hZ.apply_eq_smul
  have h2 : ρ x⁻¹ * Z = ζ⁻¹ • Z := by
    calc
      _ = ζ⁻¹ • (ρ x⁻¹ * (ρ x * Z)) := by
        rw [h1, mul_smul_comm, inv_smul_smul₀ hz]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  apply smul_left_injective Ω hn
  have he := congrArg (fun A => A * Z) (ESWild.trace_relation ρ hd x)
  rw [add_mul, h1, h2, smul_mul_assoc, one_mul] at he
  dsimp only
  rw [add_smul, he]

variable {E R : Type*} [Field E] [CharZero E] [Ring R] [Nontrivial R] [Algebra E R]
  [Algebra E Ω]

theorem cyclotomic_trace (r : R →ₐ[E] Mat Ω)
    (hb : Function.Injective (r.toLinearMap.liftBaseChange Ω)) (X : Γ →* R)
    (hi : Function.Injective (fun x ↦ r (X x))) (hd : ∀ x, (r (X x)).det = 1)
    (x : Γ) :
    ∃ (t : E) (ζ : Ω), IsPrimitiveRoot ζ (orderOf x) ∧
      algebraMap E Ω t = ζ + ζ⁻¹ ∧ X x + X x⁻¹ = algebraMap E R t := by
  let ρ := r.toMonoidHom.comp X
  obtain ⟨ζ, hz, he⟩ := primitive_trace ρ hi hd x
  obtain ⟨t, e, et⟩ := scalar_descent r hb (X x + X x⁻¹) (ρ x).trace
    ((map_add _ _ _).trans (ESWild.trace_relation ρ hd x))
  exact ⟨t, ζ, hz, e.trans he, et⟩

omit [IsAlgClosed Ω] [CharZero E] in
theorem discriminant_ne_zero {n : ℕ} (hn : 2 < n) {ζ : Ω} (hz : IsPrimitiveRoot ζ n)
    {t : E} (ht : algebraMap E Ω t = ζ + ζ⁻¹) : t ^ 2 - 4 ≠ 0 := by
  intro h
  have he := congrArg (algebraMap E Ω) h
  rw [map_sub, map_pow, ht, map_ofNat, map_zero] at he
  have hh : (ζ - ζ⁻¹) ^ 2 = 0 := by
    have hne := hz.ne_zero (by omega)
    linear_combination he - 4 * (mul_inv_cancel₀ hne)
  have hm : ζ ^ 2 = 1 := by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.mp (sq_eq_zero_iff.mp hh)]
    exact mul_inv_cancel₀ (hz.ne_zero (by omega))
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) (hz.dvd_of_pow_eq_one 2 hm))

end NumberFieldES.Block
