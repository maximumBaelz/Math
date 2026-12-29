import AtlasFilling
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Module.Connected

/-! Lifting holomorphic disk maps through an unramified covering of a
charted complex curve. The lift is first constructed topologically. -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Fill.Surface.UniformCover

abbrev D := ↥(ball (0 : ℂ) 1)

def origin : D := ⟨0, mem_ball_self zero_lt_one⟩

/-- Values outside the disk are immaterial. This extension lets us use the
ordinary complex derivative at every point of the open disk. -/
def cut (z : ℂ) : D := if h : z ∈ ball (0 : ℂ) 1 then ⟨z,h⟩ else origin

@[simp] theorem cut_val (z : D) : cut (z : ℂ) = z := by simp [cut,z.property]

theorem cut_cont (z : D) : ContinuousAt cut (z : ℂ) := by
  rw [ContinuousAt, cut_val, nhds_induced, tendsto_comap_iff]
  apply tendsto_id.congr'
  filter_upwards [isOpen_ball.mem_nhds z.property] with w hw
  simp [cut,hw]

def ambient (v : D → D) (z : ℂ) : ℂ := v (cut z)

@[simp] theorem ambient_val (v : D → D) (z : D) :
    ambient v (z : ℂ) = (v z : ℂ) := by simp [ambient]

theorem ambient_maps (v : D → D) : MapsTo (ambient v) (ball 0 1) (ball 0 1) :=
  fun z _ => (v (cut z)).property

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Local expression of a map from the disk, in a chart centered at its image. -/
def coord (j : D → S) (z : D) : ℂ → ℂ :=
  (extChartAt 𝓘(ℂ) (j z)) ∘ j ∘ cut

/-- The usual coordinate criterion for a holomorphic immersion into a
complex curve. Nonvanishing of the derivative entails differentiability. -/
structure Unramified (j : D → S) : Prop where
  cont : Continuous j
  nz : ∀ z : D, deriv (coord j z) (z : ℂ) ≠ 0

variable {p j : D → S}

theorem Unramified.hol (hj : Unramified j) (z : D) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (j ∘ cut) (z : ℂ) := by
  apply mdifferentiableAt_iff_target.mpr
  refine ⟨hj.cont.continuousAt.comp (cut_cont z), ?_⟩
  rw [Function.comp_apply, cut_val, mdifferentiableAt_iff_differentiableAt]
  exact differentiableAt_of_deriv_ne_zero (hj.nz z)

theorem coord_diff (z : D) (hj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (j ∘ cut) (z : ℂ)) :
    DifferentiableAt ℂ (coord j z) (z : ℂ) := by
  have h := (mdifferentiableAt_iff_target.mp hj).2
  rw [Function.comp_apply, cut_val, mdifferentiableAt_iff_differentiableAt] at h
  exact h

/-- Divide the coordinate derivative of the original map by that of the
covering map. Continuity comes from the topological lifting theorem. -/
theorem lift_deriv (hp : Unramified p) {v : D → D} (hv : Continuous v)
    (he : ∀ z, p (v z) = j z) (z : D)
    (hj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (j ∘ cut) (z : ℂ)) :
    HasDerivAt (ambient v) (deriv (coord j z) z / deriv (coord p (v z)) (v z)) (z : ℂ) := by
  have hc : ContinuousAt (ambient v) (z : ℂ) :=
    (continuous_subtype_val.comp hv).continuousAt.comp (cut_cont z)
  have hd : HasDerivAt (coord p (v z)) (deriv (coord p (v z)) (v z)) (ambient v z) := by
    rw [ambient_val]
    exact (differentiableAt_of_deriv_ne_zero (hp.nz (v z))).hasDerivAt
  apply HasDerivAt.of_comp_left hc hd (coord_diff z hj).hasDerivAt (hp.nz (v z))
  refine Eventually.of_forall fun w => ?_
  simp only [coord, Function.comp_apply, ambient, cut_val, he]

theorem lift_hol (hp : Unramified p) {v : D → D} (hv : Continuous v)
    (he : ∀ z, p (v z) = j z)
    (hj : ∀ z : D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (j ∘ cut) (z : ℂ)) :
    DifferentiableOn ℂ (ambient v) (ball 0 1) := fun z hz =>
  (lift_deriv hp hv he ⟨z,hz⟩ (hj _)).differentiableAt.differentiableWithinAt

theorem lift_immersion (hp : Unramified p) (hj : Unramified j) {v : D → D}
    (hv : Continuous v) (he : ∀ z, p (v z) = j z) : Disc.Immersion (ambient v) := by
  refine ⟨lift_hol hp hv he hj.hol, ambient_maps v, ?_⟩
  intro z hz
  let x : D := ⟨z,hz⟩
  change deriv (ambient v) (x : ℂ) ≠ 0
  rw [(lift_deriv hp hv he x (hj.hol x)).deriv]
  exact div_ne_zero (hj.nz x) (hp.nz (v x))

omit [ChartedSpace ℂ S] in
/-- The open disk is convex and open, giving the two topological hypotheses
for existence and uniqueness of lifts with a prescribed starting point. -/
theorem lift_disk (hc : IsCoveringMap p) (hj : Continuous j) (x y : D) (h : p y = j x) :
    ∃ v : D → D, Continuous v ∧ v x = y ∧ ∀ z, p (v z) = j z := by
  have : ContractibleSpace D := contractibleSpace_ball zero_lt_one
  have : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨v, ⟨hv,he⟩, _⟩ := hc.existsUnique_continuousMap_lifts ⟨j,hj⟩ x y h
  exact ⟨v, v.continuous, hv, fun z => congrFun he z⟩

end Fill.Surface.UniformCover
