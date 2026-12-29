import Profile
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem center_cost {u : Ω → ℝ} (hu : Integrable u μ)
    (hu2 : Integrable (fun x => u x ^ 2) μ) (h0 : ∫ x, u x ∂μ = 0) (c : ℝ) :
    ∫ x, u x ^ 2 ∂μ ≤ ∫ x, (u x - c)^2 ∂μ := by
  have hcross := hu.const_mul (2*c)
  have hconst := integrable_const (μ := μ) (c^2)
  have eq : (fun x => (u x - c)^2) =
      (fun x => (u x ^ 2 - 2*c*u x) + c^2) := by funext x; ring
  have hi : Integrable (fun x => u x ^ 2 - 2*c*u x) μ := hu2.sub hcross
  rw [eq, integral_add hi hconst, integral_sub hu2 hcross,
      integral_const_mul, h0, integral_const, smul_eq_mul]
  simp only [mul_zero, sub_zero]
  exact le_add_of_nonneg_right (by positivity)

variable {X : Type*}

def metric (F : X → ℝ) : ℝ := ⨅ x, Real.exp (2 * F x)

theorem metric_le (F : X → ℝ) (p : X) : metric F ≤ Real.exp (2*F p) :=
  ciInf_le ⟨0, by rintro _ ⟨x,rfl⟩; exact (Real.exp_pos _).le⟩ p

theorem metric_nonneg [Nonempty X] (F : X → ℝ) : 0 ≤ metric F :=
  le_ciInf fun _ => (Real.exp_pos _).le

/-- Variational inputs for a compact eigenfunction on the common open set.
The measure is the compact area. The weighted integral uses the cusp area.
The last two fields express the two energy identities/inequalities separately. -/
structure Rayleigh (F : X → ℝ) (lam gap : ℝ) where
  space : Type
  [meas : MeasurableSpace space]
  area : Measure space
  [finite : IsFiniteMeasure area]
  point : space → X
  u : space → ℝ
  c : ℝ
  energy : ℝ
  integrable : Integrable u area
  squared : Integrable (fun x => u x ^ 2) area
  nonzero : 0 < ∫ x, u x ^ 2 ∂area
  mean : ∫ x, u x ∂area = 0
  weighted : Integrable (fun x => Real.exp (2*F (point x)) * (u x - c)^2) area
  gpos : 0 ≤ gap
  eigen : energy = lam * ∫ x, u x ^ 2 ∂area
  poincare : gap * (∫ x, Real.exp (2*F (point x)) * (u x - c)^2 ∂area) ≤ energy

theorem comparison [Nonempty X] {F : X → ℝ} {lam gap : ℝ}
    (v : Rayleigh F lam gap) : metric F * gap ≤ lam := by
  let := v.meas
  let := v.finite
  have hm := metric_nonneg F
  have h1 := center_cost v.integrable v.squared v.mean v.c
  have h2 : metric F * (∫ x, (v.u x - v.c)^2 ∂v.area) ≤
      ∫ x, Real.exp (2*F (v.point x)) * (v.u x - v.c)^2 ∂v.area := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg _ v.weighted
    · exact Eventually.of_forall fun x => mul_le_mul_of_nonneg_right
        (metric_le F (v.point x)) (sq_nonneg _)
    · exact Eventually.of_forall fun x => mul_nonneg hm (sq_nonneg _)
  apply (mul_le_mul_iff_left₀ v.nonzero).mp
  rw [mul_comm (metric F), mul_assoc, ← v.eigen]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h1 hm).trans h2) v.gpos).trans v.poincare

end Fill

