import Completion
import RankinConsequences
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill
open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

variable {N : ℕ} [NeZero N] {F : X → ℝ}

def pairing (u v : ℍ → ℝ) (z : ℍ) : ℝ :=
  deriv (u ∘ (coords z).x) 0 * deriv (v ∘ (coords z).x) 0 +
  deriv (u ∘ (coords z).y) 0 * deriv (v ∘ (coords z).y) 0

/-- An eigenfunction in weak form on the compactification. Test at all
cusps, including constants, without pre-imposing a mean or a Rayleigh quotient. -/
def Weak (N : ℕ) (F : X → ℝ) (u : ℍ → ℝ) (μ : ℝ) : Prop :=
  u ∈ filledTests N ∧ u ≠ 0 ∧
    ∀ v ∈ filledTests N,
      (∫ z, pairing u v z ∂area N) = μ * ∫ z, ratio F z * u z * v z ∂area N

def positiveValues (N : ℕ) (F : X → ℝ) : Set ℝ :=
  {μ | 0 < μ ∧ ∃ u, Weak N F u μ}

variable {u : ℍ → ℝ} {μ : ℝ}

omit [NeZero N] in
theorem constant_test (N : ℕ) : (fun _ : ℍ => (1:ℝ)) ∈ filledTests N := by
  exact ⟨⟨⟨fun _ => 1,contDiffOn_const,fun _ => rfl⟩,fun _ _ _ => rfl⟩,
    fun _ => ⟨fun _ => 1,contDiffOn_const,fun _ => rfl⟩⟩

omit [NeZero N] in
theorem Weak.centered (hu : Weak N F u μ) (hp : 0 < μ) :
    (∫ z, ratio F z * u z ∂area N) = 0 := by
  have eq := hu.2.2 _ (constant_test N)
  have hz (z : ℍ) : pairing u (fun _ => 1) z = 0 := by
    simp [pairing,Function.comp_def]
  simp only [hz, integral_zero,mul_one] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left hp.ne'

theorem Weak.identity (hu : Weak N F u μ) (hn : 7 ≤ N) (h : Uniformized N F) :
    energy coords (filledArea (area N) hn h) u =
      μ * mass2 (filledArea (area N) hn h) u := by
  have eq := hu.2.2 _ hu.1
  rw [conformal]
  simpa only [mass2,grad,pairing,pow_two,mul_assoc,show (filledArea (area N) hn h).w =
    ratio F from rfl] using eq

end Surface
end Fill

