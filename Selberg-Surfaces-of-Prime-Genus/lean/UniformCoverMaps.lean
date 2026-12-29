import UniformCoverLift

/-! The modular action lifts to disk self-maps compatible with a fixed
developing map. The required choice of each lift is fixed at a single point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric Topology UpperHalfPlane
open scoped Manifold
namespace Fill.Surface.UniformCover

/-- The exponential cusp parameter, with values in the open disk. -/
def q (N : ℕ) [NeZero N] (z : ℍ) : D := ⟨qmap N z, qmap_mem (NeZero.pos N) z⟩

theorem q_cont (N : ℕ) [NeZero N] : Continuous (q N) := by
  have hc : Continuous (qmap N) :=
    continuous_iff_continuousAt.mpr fun z => (qmap_deriv N z).continuousAt
  exact (hc.comp continuous_coe).subtype_mk _

@[simp] theorem diskLift_q (N : ℕ) [NeZero N] (v : D → D) (z : ℍ) :
    diskLift N (ambient v) z = (v (q N z) : ℂ) := ambient_val v (q N z)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {N : ℕ} [NeZero N] {p j : D → S}

/-- Only holomorphic extensions of the modular transformations on the
filled curve are used here. Their lifts are constructed below. -/
def Extends (N : ℕ) [NeZero N] (j : D → S) : Prop :=
  ∀ g : G, ∃ A : S → S, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A ∧
    ∀ z : ℍ, j (q N (g • z)) = A (j (q N z))

theorem lifted_action (hc : IsCoveringMap p) (hp : Unramified p)
    (ha : Extends N j) {v : D → D} (hv : Continuous v) (he : ∀ x, p (v x) = j x) :
    EquivariantDisk N (ambient v) := by
  intro g
  obtain ⟨A, hA, hcom⟩ := ha g
  let z₀ := UpperHalfPlane.I
  let x := v (q N z₀)
  let y := v (q N (g • z₀))
  have hxy : p y = (A ∘ p) x := by
    simp only [x, y, Function.comp_apply, he, hcom]
  obtain ⟨u, hu, hfix, hu'⟩ := lift_disk hc (hA.continuous.comp hc.continuous) x y hxy
  have hhol : ∀ z : D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((A ∘ p) ∘ cut) (z : ℂ) :=
    fun z => (hA _).comp _ (hp.hol z)
  refine ⟨ambient u, lift_hol hp hu hu' hhol, ambient_maps u, ?_⟩
  have hg : Continuous (fun z : ℍ => (g • z : ℍ)) := continuous_const_smul (g.mapGL ℝ)
  have hEq : (fun z : ℍ => v (q N (g • z))) = (fun z : ℍ => u (v (q N z))) := by
    refine hc.eq_of_comp_eq (hv.comp ((q_cont N).comp hg))
      (hu.comp (hv.comp (q_cont N))) ?_ z₀ hfix.symm
    funext z
    simp only [Function.comp_apply, hu', he, hcom]
  intro z
  rw [diskLift_q, diskLift_q, ambient_val, congrFun hEq z]

/-- A holomorphic covering of the curve and an unramified disk chart
give the developing map. We retain its projection identity on the whole
disk, including the center. -/
theorem develop (hc : IsCoveringMap p) (onto : Function.Surjective p)
    (hp : Unramified p) (hj : Unramified j) (ha : Extends N j) :
    ∃ v : D → D, (∀ x, p (v x) = j x) ∧
      Disc.Immersion (ambient v) ∧ EquivariantDisk N (ambient v) := by
  obtain ⟨e,he⟩ := onto (j origin)
  obtain ⟨v,hv,_,hl⟩ := lift_disk hc hj.cont origin e he
  exact ⟨v,hl,lift_immersion hp hj hv hl,lifted_action hc hp ha hv hl⟩

theorem exists_disk (hc : IsCoveringMap p) (onto : Function.Surjective p)
    (hp : Unramified p) (hj : Unramified j) (ha : Extends N j) :
    ∃ f, Disc.Immersion f ∧ EquivariantDisk N f := by
  obtain ⟨v,_,hv,he⟩ := develop hc onto hp hj ha
  exact ⟨ambient v,hv,he⟩

end Fill.Surface.UniformCover
