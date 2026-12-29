import TwistedCusps
import SlashMixed

/-! Analytic closure and linearity before passing to coordinates. -/
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

namespace Base
variable (B : Base M μ)

def twist (l : Good M) (v : B.V) : Form :=
  (Real.sqrt (l.val:ℝ) : ℂ)⁻¹ •
    (rescale l.val (B.form (B.D (primeUnit l) v)) +
      ∑ b ∈ Finset.range l.val, lower l b (B.form v))

theorem twist_apply (l : Good M) (v : B.V) (z : ℂ) :
    B.twist l v z =
      (Real.sqrt (l.val:ℝ) : ℂ)⁻¹ *
      (B.form (B.D (primeUnit l) v) ((l.val:ℂ)*z) +
       ∑ b ∈ Finset.range l.val, B.form v ((z+b)/l.val)) := by
  simp only [twist, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, rescale,
    lower, Function.comp_apply, smul_eq_mul]

theorem twist_regular (l : Good M) (v : B.V) :
    RegularAt (l.val*M) μ (B.twist l v) := by
  apply RegularAt.smul
  apply (B.big_regular l _).add
  exact RegularAt.sum _ _ (fun b hb => B.small_regular l v b (Finset.mem_range.mp hb))

theorem twist_add (l : Good M) (v w : B.V) (z : ℂ) :
    B.twist l (v+w) z = B.twist l v z + B.twist l w z := by
  simp only [twist_apply,map_add,Pi.add_apply,Finset.sum_add_distrib]
  ring

theorem twist_smul (l : Good M) (c : ℂ) (v : B.V) (z : ℂ) :
    B.twist l (c • v) z = c • B.twist l v z := by
  simp only [twist_apply,map_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  ring

end Base
end Fill.Lift.Slash
