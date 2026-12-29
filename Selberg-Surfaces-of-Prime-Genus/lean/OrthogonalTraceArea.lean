import Domain
import NonemptyTest
import TraceEndpoint
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! Change variables on the principal congruence cover by any modular matrix.
Normality transports the fundamental domain. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.NewTrace

open MeasureTheory UpperHalfPlane CongruenceSubgroup Fill.Surface Set
open scoped MatrixGroups Pointwise

variable {N : ℕ}

theorem modular_area_integral (hN : 2 < N) (g : Modular) (F : ℍ → ℂ)
    (hinv : ∀ γ ∈ Gamma N, ∀ z : ℍ, F (γ • z) = F z) :
    (∫ z, F (g • z) ∂area N) = ∫ z, F z ∂area N := by
  let : NeZero N := ⟨by omega⟩
  let : (Gamma N).Normal := Gamma_normal N
  let T : ℍ ≃ ℍ := MulAction.toPerm (g.mapGL ℝ)
  have ht : IsFundamentalDomain (Gamma N) (T '' region N) volume := by
    apply (region_fundamental hN).image_of_equiv T
      (measurePreserving_smul (g.mapGL ℝ)⁻¹ volume).quasiMeasurePreserving
      (MulAut.conjNormal (H := Gamma N) g).symm.toEquiv
    intro γ z
    change g • (((MulAut.conjNormal g).symm γ).val • z) = γ.val • (g • z)
    rw [MulAut.conjNormal_symm_apply, mul_smul, mul_smul, smul_inv_smul]
  have he := (measurePreserving_smul (g.mapGL ℝ) volume).setIntegral_image_emb
    (measurableEmbedding_const_smul _) F (region N)
  exact he.symm.trans (ht.setIntegral_eq (region_fundamental hN) (fun γ => hinv γ.val γ.property))

theorem modular_support_pos (hN : 2 < N) {F : ℍ → ℂ}
    (hc : Continuous F) (hinv : ∀ γ ∈ Gamma N, ∀ z : ℍ, F (γ • z) = F z)
    {x : ℍ} (hx : F x ≠ 0) : 0 < area N (Function.support F) := by
  let : NeZero N := ⟨by omega⟩
  have ho : IsOpen (Function.support F) := isOpen_ne_fun hc continuous_const
  have hp := Witness.open_mass ho ⟨x,hx⟩
  have hi (g : Gamma N) : g • Function.support F = Function.support F := by
    ext w
    rw [mem_smul_set_iff_inv_smul_mem,Function.mem_support,Function.mem_support]
    change F (g.val⁻¹ • w) ≠ 0 ↔ _
    rw [hinv _ ((Gamma N).inv_mem g.property)]
  rw [area,Measure.restrict_apply' (measurableSet_region N)]
  exact pos_iff_ne_zero.mpr fun h =>
    hp.ne' ((region_fundamental hN).measure_zero_of_invariant _ hi h)

end Selberg.NewTrace
