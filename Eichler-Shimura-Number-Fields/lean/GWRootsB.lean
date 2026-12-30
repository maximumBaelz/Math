import GWComplete
import ESRootDescentB
set_option autoImplicit false
noncomputable section
namespace NumberFieldES.Wang
variable {K : Type} [Field K] [CharZero K]

/-- If each individual automorphism fixes a root of the specified
degree then a single n-th root belongs to K. -/
theorem descent (u : Kˣ) {n : ℕ} (hn : n ≠ 0)
    (hf : ∀ g : Gal(AlgebraicClosure K/K), ∃ z : AlgebraicClosure K,
      z^(if 8 ∣ n then 2*n else n) = algebraMap K (AlgebraicClosure K) u.val ∧ g z = z) :
    ∃ y : Kˣ, y^n = u := by
  by_cases hx : 8 ∣ n
  · have h' : 8 ∣ 2*n := dvd_mul_of_dvd_right hx 2
    simp only [hx, ↓reduceIte] at hf
    let _ : NeZero (2*n) := ⟨Nat.mul_ne_zero (by decide) hn⟩
    refine descent_of_fixed_roots u (e := 2) (N := 2*n) rfl ?_ hf
    intro χ b hc hl
    simpa only [h', ↓reduceIte, Nat.cast_ofNat] using GW.local_to_global (2*n) χ b hc hl
  · simp only [hx, ↓reduceIte] at hf
    let _ : NeZero n := ⟨hn⟩
    refine descent_of_fixed_roots u (e := 1) (N := n) (one_mul n).symm ?_ hf
    intro χ b hc hl
    simpa only [hx, ↓reduceIte, Nat.cast_one] using GW.local_to_global n χ b hc hl

/-- A rational coordinate model for an arbitrary number field. -/
theorem number_field_copy (F : Type) [Field F] [NumberField F] :
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k), Nonempty (k ≃+* F) := by
  let i : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let e := i.equivFieldRange
  let h : NumberField i.fieldRange :=
    { to_finiteDimensional := Module.Finite.of_injective e.symm.toLinearMap e.symm.injective }
  exact ⟨i.fieldRange,h,⟨e.toRingEquiv.symm⟩⟩
end NumberFieldES.Wang
#print axioms NumberFieldES.Wang.descent
#print axioms NumberFieldES.Wang.number_field_copy
