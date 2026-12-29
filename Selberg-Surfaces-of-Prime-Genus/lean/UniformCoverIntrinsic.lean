import UniformCover
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The descended metric is independent of choices of universal covering,
base point and lift. More generally, each holomorphic map compatible with
the projections decreases the filled density. -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric Topology UpperHalfPlane
open scoped Manifold
namespace Fill.Surface
open UniformCover

private theorem decrease {f g u : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ∈ ball (0 : ℂ) 1)
    (hu : DifferentiableOn ℂ u (ball 0 1)) (hm : MapsTo u (ball 0 1) (ball 0 1))
    (he : g =ᶠ[𝓝 z] u ∘ f) :
    Disc.pullback g z ≤ Disc.pullback f z := by
  have hd := ((hu.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.comp
    z hf.hasDerivAt).congr_of_eventuallyEq he
  calc
    Disc.pullback g z = Disc.pullback u (f z) * ‖deriv f z‖ := by
      rw [Disc.pullback, Disc.pullback, hd.deriv, he.eq_of_nhds, Function.comp_apply, norm_mul,
        div_mul_eq_mul_div, mul_assoc]
    _ ≤ 2 / (1 - ‖f z‖ ^ 2) * ‖deriv f z‖ :=
      mul_le_mul_of_nonneg_right (Disc.contracts hu hm (by simpa [mem_ball] using hz))
        (norm_nonneg _)
    _ = Disc.pullback f z := div_mul_eq_mul_div _ _ _

namespace ModularCover

variable {N : ℕ} [NeZero N] (m n : ModularCover N)

theorem lift_continuous : Continuous m.lift := by
  refine Topology.IsEmbedding.subtypeVal.continuous_iff.mpr ?_
  have h : Continuous (ambient m.lift ∘ (Subtype.val : D → ℂ)) :=
    m.disc.hol.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)
  exact h.congr (fun x => ambient_val m.lift x)

/-- A holomorphic map between two models of the compactification, commuting
with the projections, is nonexpanding for the two induced disk metrics. -/
theorem density_le (A : m.Curve → n.Curve) (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A)
    (ha : ∀ z : ℍ, A (m.proj z) = n.proj z) (z : ℍ) :
    Disc.pullback (diskLift N n.f) z ≤ Disc.pullback (diskLift N m.f) z := by
  let x := m.lift (q N z)
  let y := n.lift (q N z)
  have hxy : n.p y = (A ∘ m.p) x := by
    simp only [x, y, Function.comp_apply, lift_on_interior, ha]
  obtain ⟨u, hu, hfix, hu'⟩ := lift_disk n.covering (hA.continuous.comp m.covering.continuous)
    x y hxy
  have hhol : ∀ w : D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((A ∘ m.p) ∘ cut) (w : ℂ) :=
    fun w => (hA _).comp _ (m.cover_regular.hol w)
  have he : (fun t : ℍ => n.lift (q N t)) = (fun t : ℍ => u (m.lift (q N t))) := by
    refine n.covering.eq_of_comp_eq (n.lift_continuous.comp (q_cont N))
      (hu.comp (m.lift_continuous.comp (q_cont N))) ?_ z hfix.symm
    funext t
    simp only [Function.comp_apply, hu', lift_on_interior, ha]
  apply decrease (diskLift_analytic (NeZero.pos N) m.disc z).differentiableAt
    (m.disc.maps (qmap_mem (NeZero.pos N) z)) (lift_hol n.cover_regular hu hu' hhol)
    (ambient_maps u)
  rw [← isOpenEmbedding_coe.map_nhds_eq, eventuallyEq_map]
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply, f, diskLift_q, ambient_val, congrFun he t]

theorem F_le (A : m.Curve → n.Curve) (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A)
    (ha : ∀ z : ℍ, A (m.proj z) = n.proj z) : m.F ≤ n.F := by
  intro x
  have h := m.density_le n A hA ha (rep x)
  rw [← m.density, ← n.density, section_eq, div_le_div_iff_of_pos_right (rep x).im_pos,
    Real.exp_le_exp, neg_le_neg_iff] at h
  exact h

/-- In particular, a biholomorphic identification preserving the projection
identifies the two log density ratios. -/
theorem intrinsic (A : m.Curve ≃ₜ n.Curve) (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A)
    (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A.symm)
    (ha : ∀ z : ℍ, A (m.proj z) = n.proj z) : m.F = n.F := by
  refine le_antisymm (m.F_le n A hA ha) (n.F_le m A.symm hB ?_)
  intro z
  rw [← ha, A.symm_apply_apply]

/-- In particular, the covering and the chosen lift on a fixed compactification
can be changed without changing `F`. -/
theorem independent (h : m.toModularCompactification = n.toModularCompactification) :
    m.F = n.F := by
  cases m
  cases n
  cases h
  exact intrinsic _ _ (Homeomorph.refl _) mdifferentiable_id mdifferentiable_id (fun _ => rfl)

end ModularCover
end Fill.Surface
