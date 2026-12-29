import FrickeBase
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Matrix
open scoped MatrixGroups
namespace Selberg.Fricke

variable {q r : ℕ} {a b : ℤ}

/-- The square acts by a determinant-one matrix with lower-left
entry `qr(a+1)`. -/
theorem square (h : (q : ℤ) * a - (r : ℤ) * b = 1) (hq : 0 < q) :
    ∃ γ : SL(2, ℤ), ((q*r : ℕ) : ℤ) ∣ γ 1 0 ∧
      ∀ z : ℍ, w q r a b h hq (w q r a b h hq z) = γ • z := by
  let j : SL(2, ℤ) := ⟨!![(q : ℤ)*a,b;(r : ℤ),1], by
    simp [det_fin_two]
    linear_combination h⟩
  refine ⟨g q r a b h * j, ⟨a+1, ?_⟩, ?_⟩
  · simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [g, j]
    ring
  intro z
  rw [mul_smul]
  apply congrArg (fun v : ℍ => g q r a b h • v)
  apply UpperHalfPlane.ext
  change (q : ℂ) * (w q r a b h hq z : ℂ) = ((j • z : ℍ) : ℂ)
  rw [action, Fill.Lift.action,
    show (q : ℂ) * r * z + q = (q : ℂ) * ((r : ℂ) * z + 1) by ring,
    ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq.ne' : (q : ℂ) ≠ 0)]
  simp [j]

/-- Conjugation by the partial Fricke transformation preserves Γ₀(qr). -/
theorem normalizes (h : (q : ℤ) * a - (r : ℤ) * b = 1) (hq : 0 < q)
    (γ : SL(2, ℤ)) (hγ : ((q*r : ℕ) : ℤ) ∣ γ 1 0) :
    ∃ δ : SL(2, ℤ), ((q*r : ℕ) : ℤ) ∣ δ 1 0 ∧
      ∀ z : ℍ, w q r a b h hq (γ • z) = δ • w q r a b h hq z := by
  obtain ⟨k, hk⟩ := hγ
  rw [Nat.cast_mul] at hk
  have hdet := γ.det_coe
  rw [det_fin_two, hk] at hdet
  let j : SL(2, ℤ) := ⟨!![γ 0 0,(q : ℤ)*γ 0 1;(r : ℤ)*k,γ 1 1], by
    simp [det_fin_two]
    linear_combination hdet⟩
  let G := g q r a b h
  refine ⟨G * j * G⁻¹, ⟨γ 0 0 + q*k - r*γ 0 1 - γ 1 1, ?_⟩, ?_⟩
  · simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp [G, g, j]
    ring
  intro z
  change G • Fill.Lift.dilate hq (γ • z) = (G * j * G⁻¹) • (G • Fill.Lift.dilate hq z)
  rw [mul_smul, inv_smul_smul, mul_smul]
  apply congrArg (fun v : ℍ => G • v)
  apply UpperHalfPlane.ext
  change (q : ℂ) * ((γ • z : ℍ) : ℂ) = _
  rw [Fill.Lift.action, Fill.Lift.action, hk]
  simp [j, Fill.Lift.dilate]
  ring

end Selberg.Fricke
