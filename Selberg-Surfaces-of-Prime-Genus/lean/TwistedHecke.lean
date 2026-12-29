import TwistedAction
import TwistedFinite
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

namespace Base
variable (B : Base M μ)

theorem twist_exists (l : Good M) (v : B.V) :
    ∃ w : B.V, ∀ z : ℍ, B.form w z = B.twist l v z := by
  by_cases hn : ∃ z : ℍ, B.twist l v z ≠ 0
  · obtain ⟨hs,he,hb,hc⟩ := B.twist_regular l v
    have hi := B.twist_invariant l v
    exact B.complete _ ⟨⟨hs,hn,he,hb,short_period l hs hc hi⟩,hi⟩
  push Not at hn
  exact ⟨0,by simp [hn]⟩

def operator (l : Good M) : Module.End ℂ B.V where
  toFun v := (B.twist_exists l v).choose
  map_add' v w := by
    apply B.ext_on
    intro z
    refine Eq.trans ((B.twist_exists l (v+w)).choose_spec z) ?_
    simp only [twist_add,map_add,Pi.add_apply,(B.twist_exists l v).choose_spec,
      (B.twist_exists l w).choose_spec]
  map_smul' c v := by
    apply B.ext_on
    intro z
    refine Eq.trans ((B.twist_exists l (c • v)).choose_spec z) ?_
    simp only [twist_smul,map_smul,Pi.smul_apply,RingHom.id_apply,
      (B.twist_exists l v).choose_spec]

theorem operator_formula : B.Formula B.operator := by
  intro l v z
  exact ((B.twist_exists l v).choose_spec z).trans (B.twist_apply l v z)

end Base

def heckeSpace (M : ℕ) (μ : ℝ) [FiniteDimensional ℂ (eigenspace M μ)] : Space M μ :=
  let b := canonical M μ
  b.toSpace b.operator b.operator_formula

end Fill.Lift.Slash

