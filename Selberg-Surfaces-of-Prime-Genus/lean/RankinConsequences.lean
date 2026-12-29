import RankinMinimum
import Filling

/-!
# The exact comparison coefficient

Specializations of the metric results after proving the numerical
lattice identity.  The metric model remains explicit.  In particular
the spectral inequality on the punctured surface is still an antecedent.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology Asymptotics
namespace Fill.Surface
open Q
variable {N : ℕ} [NeZero N] {F : X → ℝ}

theorem coefficient_exact : coefficient = 45 * L₃ := by
  rw [coefficient,recover rankinValue]

theorem quantitative_B_exact (hn : 7 ≤ N) (h : Uniformized N F) :
    metric F * cuspGap (area N) N ≤ filledGap (area N) hn h ∧
    factor N L₃ ≤ metric F ∧ 1+45*L₃/(N:ℝ)^2 < factor N L₃ ∧
    (1/4 ≤ cuspGap (area N) N → 1/4 + 45*L₃/(4*(N:ℝ)^2) < filledGap (area N) hn h) :=
  quantitative_B hn h rankinValue

theorem asymptotic_B_exact {f : ℕ → X → ℝ} (hu : ∀ n, 7 ≤ n → Uniformized n (f n)) :
    (fun n : ℕ => metric (f n) - (1+45*L₃/(n:ℝ)^2)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)⁻¹)^4) :=
  precise_asymptotic rankinValue hu

end Fill.Surface
