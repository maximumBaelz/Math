import Atlas
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
set_option autoImplicit false
noncomputable section
open Set Metric UpperHalfPlane Filter Topology
namespace Fill.Surface

/-- Each modular transformation lifts to a holomorphic self-map of the target
disk. There is no requirement of an isometry or of compatibility of the lifts
with multiplication. -/
def EquivariantDisk (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ g : G, ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧
    MapsTo u (ball 0 1) (ball 0 1) ∧
    ∀ z : ℍ, diskLift N f (g • z : ℍ) = u (diskLift N f z)

namespace EquivariantDisk

private def action (g : G) (w : ℂ) : ℂ := ↑(g • ofComplex w : ℍ)

private theorem action_value (g : G) (z : ℍ) :
    action g z = ↑(g • z : ℍ) := by rw [action, ofComplex_apply]

private theorem action_deriv (g : G) (z : ℍ) :
    HasDerivAt (action g) (1 / denom (g.mapGL ℝ) z ^ 2) (z : ℂ) := by
  have h : (g.mapGL ℝ).val.det = 1 := by
    change ((g.mapGL ℝ).det : ℝ) = 1
    rw [Matrix.SpecialLinearGroup.det_mapGL]
    rfl
  have hd := (hasStrictDerivAt_smul (g := g.mapGL ℝ)
    (by rw [h]; norm_num) z).hasDerivAt
  rw [h, Complex.ofReal_one] at hd
  exact hd

private theorem action_scale (g : G) (z : ℍ) :
    ‖deriv (action g) z‖ * z.im = (g • z : ℍ).im := by
  rw [(action_deriv g z).deriv, norm_div, norm_one, norm_pow,
    one_div, inv_mul_eq_div, ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  rfl

variable {N : ℕ} {f : ℂ → ℂ}

private theorem contract (hn : 0 < N) (hf : Disc.Immersion f) (he : EquivariantDisk N f)
    (g : G) (z : ℍ) :
    Disc.pullback (diskLift N f) (g • z : ℍ) * (g • z : ℍ).im ≤
      Disc.pullback (diskLift N f) z * z.im := by
  obtain ⟨u, hu, hm, ha⟩ := he g
  let d := diskLift N f
  have hz : ‖d z‖ < 1 := hf.image (qmap_mem hn z)
  have hd (v : ℍ) : HasDerivAt d (deriv d v) (v : ℂ) :=
    (diskLift_analytic hn hf v).differentiableAt.hasDerivAt
  have hd₁ := (hd (g • z)).comp_of_eq (z : ℂ)
    (action_deriv g z).differentiableAt.hasDerivAt (action_value g z).symm
  have hd₂ := (hu.differentiableAt (isOpen_ball.mem_nhds
    (show d z ∈ ball (0 : ℂ) 1 by simpa [mem_ball]))).hasDerivAt.comp (z : ℂ) (hd z)
  have eq : u ∘ d =ᶠ[𝓝 (z : ℂ)] d ∘ action g := by
    rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map]
    exact Eventually.of_forall fun v => by
      simpa only [Function.comp_apply, action_value] using (ha v).symm
  have ht := congrArg norm ((hd₁.congr_of_eventuallyEq eq).unique hd₂)
  rw [norm_mul, norm_mul] at ht
  change Disc.pullback d (g • z : ℍ) * (g • z : ℍ).im ≤ Disc.pullback d z * z.im
  rw [← action_scale, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ z.im_pos.le
  calc
    Disc.pullback d (g • z : ℍ) * ‖deriv (action g) z‖ =
        Disc.pullback u (d z) * ‖deriv d z‖ := by
      have e : d (g • z : ℍ) = u (d z) := ha z
      rw [Disc.pullback, Disc.pullback, e, div_mul_eq_mul_div, div_mul_eq_mul_div,
        mul_assoc, mul_assoc, ht]
    _ ≤ 2 / (1 - ‖d z‖ ^ 2) * ‖deriv d z‖ :=
      mul_le_mul_of_nonneg_right (Disc.contracts hu hm hz) (norm_nonneg _)
    _ = Disc.pullback d z := div_mul_eq_mul_div _ _ _

/-- Apply contraction also to the lift of the inverse transformation.
Equality of the two relative densities follows. -/
theorem modular (hn : 0 < N) (hf : Disc.Immersion f) (he : EquivariantDisk N f) :
    ModularDisk N f := by
  intro g z
  have h₁ := contract hn hf he g z
  have h₂ := contract hn hf he g⁻¹ (g • z)
  rw [inv_smul_smul] at h₂
  have ht := le_antisymm h₁ h₂
  rw [logRatio, logRatio, div_div, div_div, mul_comm (g • z : ℍ).im,
    mul_comm z.im, ht]

end EquivariantDisk
end Fill.Surface
