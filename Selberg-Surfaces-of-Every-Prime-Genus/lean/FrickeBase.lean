import Maass
import Dilation
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Matrix
open scoped MatrixGroups
namespace Selberg.Fricke

/-- The unimodular factor of the partial Fricke involution. -/
def g (q r : ℕ) (a b : ℤ) (h : (q : ℤ) * a - (r : ℤ) * b = 1) : SL(2, ℤ) :=
  ⟨!![a,b;(r : ℤ),(q : ℤ)], by
    simp [Matrix.det_fin_two]
    linear_combination h⟩

/-- The transformation with matrix `[[qa,b],[qr,q]]`, factored as
a dilation followed by the action of `g`. -/
def w (q r : ℕ) (a b : ℤ) (h : (q : ℤ) * a - (r : ℤ) * b = 1)
    (hq : 0 < q) (z : ℍ) : ℍ :=
  g q r a b h • Fill.Lift.dilate hq z

theorem action {q r : ℕ} {a b : ℤ} (h : (q : ℤ) * a - (r : ℤ) * b = 1)
    (hq : 0 < q) (z : ℍ) :
    (w q r a b h hq z : ℂ) =
      ((q : ℂ) * a * z + b) / ((q : ℂ) * r * z + q) := by
  rw [w, Fill.Lift.action]
  simp [g, Fill.Lift.dilate]
  ring

end Selberg.Fricke
