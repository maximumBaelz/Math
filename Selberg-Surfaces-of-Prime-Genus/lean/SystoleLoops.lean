import SystoleMetric
import SystoleGeodesic

/-!
# Essential loops and displacement

The length spectrum here uses rectifiable loops on the orbit surface,
with noncontractibility defined by path homotopy. A shortest loop will
in fact be an isometric copy of the metric circle of its length.
-/

set_option autoImplicit false
noncomputable section
open Set Topology UpperHalfPlane
open scoped unitInterval ENNReal
namespace Selberg
namespace Sys

variable {Γ : Lattice} {x : OrbitSurface Γ}

def lengths (Γ : Lattice) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ (x : OrbitSurface Γ) (c : Path x x), Essential c ∧
    length Γ c = ENNReal.ofReal r}

/-- The two arcs between any pair of points have lengths L(t−s)
and L(1−t+s). Their minimum is the distance in the surface. This
includes the geodesic condition across the closing point. -/
def MetricCircle (c : Path x x) (L : ℝ) : Prop :=
  ∀ (s t : unitInterval), s ≤ t →
    separation (c t) (c s) = min (L * ((t:ℝ)-s)) (L * (1-((t:ℝ)-s)))

lemma length_ge (cl : ClosedSurface Γ) {c : Path x x} {u : C(unitInterval,ℍ)}
    (h : Lifts c u) : ENNReal.ofReal (dist (u 1) (u 0)) ≤ length Γ c := by
  rw [length_lift cl h,← edist_dist]
  exact eVariationOn.edist_le _ (mem_univ _) (mem_univ _)

theorem essential_move (cl : ClosedSurface Γ) {c : Path x x} (hc : Essential c) :
    ∃ (u : C(unitInterval,ℍ)) (g : Γ), Lifts c u ∧ g • u 0 = u 1 ∧
      g • u 0 ≠ u 0 ∧ ENNReal.ofReal (dist (g • u 0) (u 0)) ≤ length Γ c := by
  obtain ⟨u,hu⟩ := lift_exists cl c
  obtain ⟨g,he⟩ := deck_endpoint hu
  exact ⟨u,g,hu,he,by rw [he]; exact (essential_iff cl hu).mp hc, by rw [he]; exact length_ge cl hu⟩

theorem displacement_loop (cl : ClosedSurface Γ) (g : Γ) (z : ℍ) (hne : g • z ≠ z) :
    ∃ (c : Path (project Γ z) (project Γ z)) (u : C(unitInterval,ℍ)),
      Essential c ∧ Lifts c u ∧ Segment u ∧ u 0 = z ∧ u 1 = g • z ∧
      length Γ c = ENNReal.ofReal (dist (g • z) z) := by
  obtain ⟨u,hu,h0,h1⟩ := segment_exists z (g • z)
  let c : Path (project Γ z) (project Γ z) :=
    ⟨⟨project Γ ∘ u,(continuous_project _).comp u.continuous⟩,
      congrArg (project Γ) h0,(congrArg (project Γ) h1).trans (project_smul g z)⟩
  have h : Lifts c u := rfl
  refine ⟨c,u,(essential_iff cl h).mpr ?_,h,hu,h0,h1,?_⟩
  · rw [h1,h0]
    exact hne
  · rw [length_lift cl h,hu.variation,h1,h0]

lemma circle_of_shortest {c : Path x x} {u : C(unitInterval,ℍ)} (h : Lifts c u)
    (hu : Segment u) (g : Γ) (hg : g • u 0 = u 1)
    (hmin : ∀ (a : Γ) (w : ℍ), a • w ≠ w →
      dist (u 1) (u 0) ≤ dist (a • w) w) :
    MetricCircle c (dist (u 1) (u 0)) := by
  intro s t hst
  let L := dist (u 1) (u 0)
  have hst' := hu s t hst
  have ht : dist (u t) (u 1) = L * (1-(t:ℝ)) := by
    rw [dist_comm,hu t 1 le_top]
    rfl
  have hs : dist (u 0) (u s) = L * (s:ℝ) := by
    rw [dist_comm,hu 0 s bot_le]
    simp [L]
  rw [← congrFun h t, ← congrFun h s]
  change separation (project Γ (u t)) (project Γ (u s)) =
    min (L * ((t:ℝ)-s)) (L*(1-((t:ℝ)-s)))
  refine le_antisymm (le_min ((separation_le Γ _ _).trans_eq hst') ?_) ?_
  · have h1 : dist (u 1) (g • u s) = L * (s:ℝ) := by rw [← hg,action_dist]; exact hs
    have hc := separation_le Γ (u t) (g • u s)
    rw [project_smul] at hc
    apply hc.trans
    apply (dist_triangle _ (u 1) _).trans
    rw [ht,h1]
    exact le_of_eq (by ring)
  · apply le_separation
    intro v hv
    obtain ⟨a,rfl⟩ := project_eq.mp hv
    by_cases ha : a • u s = u s
    · rw [ha,hst']
      exact min_le_left _ _
    · refine (min_le_right _ _).trans ?_
      have he : L ≤ dist (a • u s) (u s) := hmin a _ ha
      have htri := dist_triangle (a • u s) (u t) (u s)
      rw [dist_comm (a • u s) (u t),hst'] at htri
      unfold L at *
      linarith

end Sys

/-- The infimum of lengths of noncontractible rectifiable loops in the
quotient metric. On a closed surface it is attained by a geodesic. -/
def systole (Γ : Lattice) : ℝ := sInf (Sys.lengths Γ)

end Selberg
