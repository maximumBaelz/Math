import Displacement
import Mathlib.Topology.Homotopy.Lifting

/-!
# Covering and essential loops on the orbit surface

The lattice may contain the ineffective center. We use the image of its
action in the permutation group for the covering theorem. Essentiality
is expressed on the quotient by ordinary path homotopy rel endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Topology UpperHalfPlane
open scoped unitInterval
namespace Selberg.Sys

variable {Γ : Lattice}

def project (Γ : Lattice) : ℍ → OrbitSurface Γ := Quotient.mk _

lemma continuous_project (Γ : Lattice) : Continuous (project Γ) := continuous_quotient_mk'

lemma project_eq {z w : ℍ} :
    project Γ z = project Γ w ↔ ∃ g : Γ, g • w = z := Quotient.eq''

@[simp] lemma project_smul (g : Γ) (z : ℍ) : project Γ (g • z) = project Γ z :=
  project_eq.mpr ⟨g,rfl⟩

lemma moves_everywhere (cl : ClosedSurface Γ) (g : Γ) {z : ℍ} (h : g • z ≠ z) (w : ℍ) :
    g • w ≠ w := fun e => h (cl.smooth g.val g.property w e z)

lemma action_dist (g : Γ) (z w : ℍ) : dist (g • z) (g • w) = dist z w :=
  (isometry_smul ℍ g.val).dist_eq _ _

def effective (Γ : Lattice) := (MulAction.toPermHom Γ ℍ).range

theorem quotient_cover (cl : ClosedSurface Γ) :
    IsQuotientCoveringMap (project Γ) (effective Γ) where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := by
    rintro ⟨_,g,rfl⟩
    exact continuous_const_smul g
  apply_eq_iff_mem_orbit := by
    intro z w
    rw [project_eq]
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨⟨_,g,rfl⟩,rfl⟩
    · rintro ⟨⟨_,g,rfl⟩,h⟩
      exact ⟨g,h⟩
  disjoint := by
    let _ := cl.proper
    intro z
    obtain ⟨U,hu,h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ z
    refine ⟨U,hu,?_⟩
    rintro ⟨_,g,rfl⟩ hg
    apply Subtype.ext
    apply Equiv.ext
    exact cl.smooth _ g.property z (h g hg)

theorem covering (cl : ClosedSurface Γ) : IsCoveringMap (project Γ) :=
  (quotient_cover cl).isCoveringMap

variable {x : OrbitSurface Γ}

def Essential (c : Path x x) : Prop := ¬ c.Homotopic (Path.refl x)

def Lifts (c : Path x x) (u : C(unitInterval,ℍ)) : Prop := project Γ ∘ u = c

lemma lift_exists (cl : ClosedSurface Γ) (c : Path x x) :
    ∃ u, Lifts c u := by
  obtain ⟨u,hu,_⟩ := (covering cl).exists_path_lifts c x.out
    (c.source.trans x.out_eq.symm)
  exact ⟨u,hu⟩

lemma deck_endpoint {c : Path x x} {u : C(unitInterval,ℍ)} (h : Lifts c u) :
    ∃ g : Γ, g • u 0 = u 1 := by
  apply project_eq.mp
  exact ((congrFun h 1).trans c.target).trans ((congrFun h 0).trans c.source).symm

theorem essential_iff (cl : ClosedSurface Γ) {c : Path x x} {u : C(unitInterval,ℍ)}
    (h : Lifts c u) : Essential c ↔ u 1 ≠ u 0 := by
  have e : x = project Γ (u 0) := ((congrFun h 0).trans c.source).symm
  constructor
  · intro hc he
    apply hc
    let v : Path (u 0) (u 0) := ⟨u,rfl,he⟩
    have hp : v.toContinuousMap.HomotopicRel (Path.refl (u 0)).toContinuousMap {0,1} :=
      SimplyConnectedSpace.paths_homotopic v _
    let f : C(ℍ,OrbitSurface Γ) := ⟨project Γ,continuous_project _⟩
    have hm := hp.comp_continuousMap f
    have ha : f.comp v.toContinuousMap = c.toContinuousMap := DFunLike.ext' h
    have hb : f.comp (Path.refl (u 0)).toContinuousMap = (Path.refl x).toContinuousMap :=
      DFunLike.ext _ _ fun _ => e.symm
    rw [ha,hb] at hm
    exact hm
  · intro he hc
    apply he
    have hc' : c.toContinuousMap.HomotopicRel (.const unitInterval x) {0,1} := hc
    have q := covering cl
    have h0 : c.toContinuousMap 0 = project Γ (u 0) := c.source.trans e
    have hu := (q.eq_liftPath_iff' h0).mpr (show project Γ ∘ u = c.toContinuousMap ∧
      u 0 = u 0 from ⟨h,rfl⟩)
    have hm := q.liftPath_apply_one_eq_of_homotopicRel hc' (u 0) h0 e
    rw [← hu, q.liftPath_const e] at hm
    exact hm

end Selberg.Sys
