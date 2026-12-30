import UniformCoverIntrinsic
import ClosedBounds
import Completion

/-! Realizing the comparison constant on the open half-plane.
The result is intrinsic to the compactification. -/
set_option autoImplicit false
noncomputable section
open Real Filter Topology Asymptotics UpperHalfPlane
namespace Fill.Surface
open Q

namespace ModularCover
variable {N : ℕ} [NeZero N] (m : ModularCover N)

/-- Ratio of the Poincaré density on the half-plane to the pullback
of the Poincaré density from the uniformizing disk. -/
def squaredRatio (z : ℍ) :=
  ((1/z.im) / Disc.pullback (diskLift N m.f) z)^2

theorem squaredRatio_eq (z : ℍ) : m.squaredRatio z = exp (2*m.F (pr z)) := by
  unfold squaredRatio
  rw [← m.density, div_div_div_cancel_right₀ z.im_pos.ne', exp_neg,
    div_inv_eq_mul, one_mul, two_mul,exp_add, sq]

theorem comparison_factor : (⨅ z : ℍ, m.squaredRatio z) = metric m.F := by
  simp only [squaredRatio_eq]
  change sInf _ = sInf _
  congr 1
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨pr z,rfl⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨z,rfl⟩ := Quotient.exists_rep p
    exact ⟨z,rfl⟩

theorem pointwise (hn : 7 ≤ N) (z : ℍ) :
    1+45*L₃/(N:ℝ)^2 < factor N L₃ ∧ factor N L₃ ≤ m.squaredRatio z := by
  rw [squaredRatio_eq]
  obtain ⟨_,h₁,h₂⟩ := metric_comparison hn m.uniformized
  exact ⟨h₂,h₁.trans (metric_le _ _)⟩

end ModularCover

/-- Levels below seven play no role in the asymptotic statement. -/
def familyRatio (M : ∀ n : ℕ, 7 ≤ n → ModularCover n) (n : ℕ) : X → ℝ :=
  if h : 7 ≤ n then
    let _ : NeZero n := ⟨by omega⟩
    (M n h).F
  else 0

theorem family_uniformized (M : ∀ n : ℕ, 7 ≤ n → ModularCover n) :
    ∀ n, 7 ≤ n → Uniformized n (familyRatio M n) := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  simp only [familyRatio,hn,↓reduceDIte]
  exact (M n hn).uniformized

theorem family_sharp (M : ∀ n : ℕ, 7 ≤ n → ModularCover n) :
    (fun n : ℕ => metric (familyRatio M n) - (1+45*L₃/(n:ℝ)^2)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)⁻¹)^4) :=
  asymptotic_B_exact (family_uniformized M)

end Fill.Surface

