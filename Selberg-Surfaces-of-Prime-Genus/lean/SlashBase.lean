import Commuting
import SlashBranches
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

structure Base (M : ℕ) (μ : ℝ) where
  V : Type
  [grp : AddCommGroup V]
  [vec : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  form : V →ₗ[ℂ] Form
  cusp : ∀ v, v ≠ 0 → oneForm M (form v) μ
  complete : ∀ f, oneForm M f μ → ∃ v, ∀ z : ℍ, form v z = f z

namespace Base
attribute [instance] grp vec finite
variable (B : Base M μ)

theorem ext_on {v w : B.V} (he : ∀ z : ℍ, B.form v z = B.form w z) : v = w := by
  by_contra h
  obtain ⟨z,hz⟩ := (B.cusp _ (sub_ne_zero.mpr h)).1.2.1
  exact hz (by rw [map_sub,Pi.sub_apply,he,sub_self])

theorem invariant (v : B.V) (g : SL(2, ℤ)) (hg : gammaOne M g) (z : ℍ) :
    B.form v (g • z : ℍ) = B.form v z := by
  by_cases h : v = 0
  · simp [h]
  exact (B.cusp v h).2 g hg z

theorem same {d : (ZMod M)ˣ} {g h : SL(2,ℤ)} (hg : Rep d g) (hh : Rep d h)
    (v : B.V) (z : ℍ) : B.form v (g • z : ℍ) = B.form v (h • z : ℍ) := by
  simpa only [mul_smul,inv_smul_smul] using B.invariant v _ (hg.same hh) (h • z)

end Base
end Fill.Lift.Slash
