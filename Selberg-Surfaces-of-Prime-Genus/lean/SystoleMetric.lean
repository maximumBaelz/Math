import SystoleCover
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Distance and path length on the quotient

Use the infimum of distances between representatives. The projection is
a local isometry, so subdivision into small intervals identifies the
metric length of a path downstairs with the length of any lift.
-/

set_option autoImplicit false
noncomputable section
open Set Topology UpperHalfPlane Metric
open scoped unitInterval ENNReal
namespace Selberg.Sys

variable {Γ : Lattice}

def spans (x y : OrbitSurface Γ) : Set ℝ :=
  {r | ∃ z w : ℍ, project Γ z = x ∧ project Γ w = y ∧ dist z w = r}

lemma spans_nonempty (x y : OrbitSurface Γ) : (spans x y).Nonempty :=
  ⟨_,x.out,y.out,x.out_eq,y.out_eq,rfl⟩

lemma spans_bdd (x y : OrbitSurface Γ) : BddBelow (spans x y) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,_,rfl⟩
  exact dist_nonneg

def separation (x y : OrbitSurface Γ) := sInf (spans x y)

lemma separation_le (Γ : Lattice) (z w : ℍ) :
    separation (project Γ z) (project Γ w) ≤ dist z w :=
  csInf_le (spans_bdd _ _) ⟨z,w,rfl,rfl,rfl⟩

lemma le_separation (z : ℍ) (y : OrbitSurface Γ) {r : ℝ}
    (h : ∀ w : ℍ, project Γ w = y → r ≤ dist z w) :
    r ≤ separation (project Γ z) y := by
  apply le_csInf (spans_nonempty _ _)
  rintro _ ⟨u,v,hu,hv,rfl⟩
  obtain ⟨g,rfl⟩ := project_eq.mp hu
  have he := h (g⁻¹ • v) ((project_smul _ _).trans hv)
  rw [← action_dist g z (g⁻¹ • v),smul_inv_smul] at he
  exact he

lemma separation_self (x : OrbitSurface Γ) : separation x x = 0 := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep x
  exact le_antisymm ((separation_le Γ z z).trans (dist_self _).le)
    (le_separation z _ (fun _ _ => dist_nonneg))

lemma separation_comm (x y : OrbitSurface Γ) : separation x y = separation y x := by
  suffices ∀ a b : OrbitSurface Γ, separation a b ≤ separation b a from
    le_antisymm (this x y) (this y x)
  intro a b
  apply le_csInf (spans_nonempty _ _)
  rintro _ ⟨z,w,rfl,rfl,rfl⟩
  exact (separation_le Γ w z).trans (dist_comm _ _).le

lemma separation_triangle (x y z : OrbitSurface Γ) :
    separation x z ≤ separation x y + separation y z := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (spans_nonempty _ _)
  rintro _ ⟨u,v,rfl,rfl,rfl⟩
  rw [sub_le_comm]
  apply le_separation v
  rintro w rfl
  exact sub_le_iff_le_add'.mpr ((separation_le Γ u w).trans (dist_triangle _ _ _))

lemma separation_open (s : Set (OrbitSurface Γ)) : IsOpen s ↔
    ∀ x ∈ s, ∃ r > 0, ∀ y, separation x y < r → y ∈ s := by
  have hq : IsQuotientMap (project Γ) := isQuotientMap_quotient_mk'
  rw [← hq.isOpen_preimage, Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨z,rfl⟩ := Quotient.exists_rep x
    obtain ⟨r,hr,hb⟩ := h z hx
    refine ⟨r,hr,?_⟩
    intro y hy
    by_contra hn
    apply hy.not_ge
    apply le_separation z
    rintro w rfl
    by_contra! hw
    exact hn (hb (mem_ball.mpr ((dist_comm _ _).trans_lt hw)))
  · intro h z hz
    obtain ⟨r,hr,hb⟩ := h (project Γ z) hz
    exact ⟨r,hr,fun w hw => hb _ ((separation_le Γ z w).trans_lt
      ((dist_comm _ _).trans_lt (mem_ball.mp hw)))⟩

@[instance_reducible] def quotientPseudoMetric (Γ : Lattice) : PseudoMetricSpace (OrbitSurface Γ) :=
  PseudoMetricSpace.ofDistTopology separation separation_self separation_comm
    separation_triangle separation_open

@[instance_reducible] def quotientMetric (cl : ClosedSurface Γ) : MetricSpace (OrbitSurface Γ) := by
  let _ := cl.proper
  let _ := quotientPseudoMetric Γ
  exact MetricSpace.ofT0PseudoMetricSpace _

lemma local_distance (cl : ClosedSurface Γ) (z : ℍ) :
    ∃ r > 0, ∀ a ∈ ball z r, ∀ b ∈ ball z r,
      separation (project Γ a) (project Γ b) = dist a b := by
  let _ := cl.proper
  obtain ⟨U,hu,h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ z
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r/3, by positivity, ?_⟩
  intro a ha b hb
  refine le_antisymm (separation_le Γ a b) (le_separation a _ ?_)
  intro w hw
  obtain ⟨g,rfl⟩ := project_eq.mp hw
  rw [Metric.mem_ball] at ha hb
  by_contra! hlt
  have hbU : b ∈ U := hrU (mem_ball.mpr (by linarith))
  have hgU : g • b ∈ U := by
    apply hrU
    rw [mem_ball]
    linarith [dist_triangle a z b, dist_triangle (g • b) a z,
      dist_comm z b, dist_comm a (g • b)]
  have he := cl.smooth _ g.property z (h g ⟨g • b,⟨b,hbU,rfl⟩,hgU⟩) b
  exact hlt.ne (congrArg (dist a) he)

/-- Metric path length on the quotient. Infinite length is allowed. -/
def length (Γ : Lattice) (c : unitInterval → OrbitSurface Γ) : ℝ≥0∞ :=
  let _ := quotientPseudoMetric Γ
  eVariationOn c univ

lemma variation_congr {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : unitInterval → X) (g : unitInterval → Y) (s : Set unitInterval)
    (he : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist (g x) (g y)) :
    eVariationOn f s = eVariationOn g s := by
  unfold eVariationOn
  apply iSup_congr
  intro p
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edist_dist, edist_dist, he _ (p.2.2.2 _) _ (p.2.2.2 _)]

theorem length_project (cl : ClosedSurface Γ) (u : C(unitInterval,ℍ)) :
    length Γ (project Γ ∘ u) = eVariationOn u univ := by
  let _ := quotientPseudoMetric Γ
  choose r hr he using local_distance cl
  let U (z : ℍ) := u ⁻¹' ball z (r z)
  have ho (z : ℍ) : IsOpen (U z) := isOpen_ball.preimage u.continuous
  have hc : univ ⊆ ⋃ z, U z := fun t _ => mem_iUnion.mpr ⟨u t,mem_ball_self (hr _)⟩
  obtain ⟨t,h0,ht,⟨n,hn⟩,hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho hc
  have heq : univ = Icc (t 0) (t n) := by
    rw [h0,hn n le_rfl]
    symm
    apply Set.eq_univ_iff_forall.mpr
    exact fun _ => ⟨bot_le,le_top⟩
  change eVariationOn (project Γ ∘ u) univ = _
  rw [heq,← eVariationOn.sum' _ ht, ← eVariationOn.sum' _ ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨z,hz⟩ := hsub i
  exact variation_congr _ _ _ fun _ ha _ hb => he z _ (hz ha) _ (hz hb)

theorem length_lift (cl : ClosedSurface Γ) {x : OrbitSurface Γ} {c : Path x x}
    {u : C(unitInterval,ℍ)} (h : Lifts c u) : length Γ c = eVariationOn u univ :=
  (congrArg (length Γ) h.symm).trans (length_project cl u)

end Selberg.Sys
