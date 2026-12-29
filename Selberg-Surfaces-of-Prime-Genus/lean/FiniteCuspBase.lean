import Dilation

/-! An interior estimate at a single point of the hyperbolic plane. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Lift.Slash

open UpperHalfPlane

def GradientAtI (μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Form) (B : ℝ), smooth f → eigen f μ →
    (∀ z : ℍ, ‖f z‖ ≤ B) → ‖fderiv ℝ f (UpperHalfPlane.I : ℂ)‖ ≤ C * B

end Fill.Lift.Slash
