import SystoleLoops
import SystoleAttainment

/-!
# The systole equals the least positive displacement

A minimizing pair gives a shortest essential loop, and the shorter
of either pair of complementary arcs on that loop realizes the
quotient distance. In particular the loop is geodesic even at the seam.
-/

set_option autoImplicit false
noncomputable section
open Set UpperHalfPlane
open scoped unitInterval ENNReal
namespace Selberg
namespace Sys

variable {Γ : Lattice}

theorem least_of_move (cl : ClosedSurface Γ) (g : Γ) (z : ℍ) (hne : g • z ≠ z)
    (hmin : ∀ (a : Γ) (w : ℍ), a • w ≠ w → dist (g • z) z ≤ dist (a • w) w) :
    IsLeast (lengths Γ) (dist (g • z) z) := by
  constructor
  · obtain ⟨c,_,hc,_,_,_,_,he⟩ := displacement_loop cl g z hne
    exact ⟨dist_nonneg,_,c,hc,he⟩
  · rintro r ⟨hr,_,c,hc,he⟩
    obtain ⟨u,a,_,_,ha,hl⟩ := essential_move cl hc
    rw [he] at hl
    exact (hmin a (u 0) ha).trans ((ENNReal.ofReal_le_ofReal_iff hr).mp hl)

theorem shortest (cl : ClosedSurface Γ) :
    ∃ (g : Γ) (z : ℍ), g • z ≠ z ∧ systole Γ = dist (g • z) z ∧
      IsLeast (lengths Γ) (systole Γ) ∧
      ∃ (c : Path (project Γ z) (project Γ z)) (u : C(unitInterval,ℍ)),
        Essential c ∧ Lifts c u ∧ Segment u ∧ u 0 = z ∧ u 1 = g • z ∧
        length Γ c = ENNReal.ofReal (systole Γ) ∧ MetricCircle c (systole Γ) := by
  obtain ⟨g,z,hne,hmin⟩ := minimum_move cl
  have hl := least_of_move cl g z hne hmin
  have hs : systole Γ = dist (g • z) z := hl.csInf_eq
  obtain ⟨c,u,hc,hu,hseg,h0,h1,hlen⟩ := displacement_loop cl g z hne
  refine ⟨g,z,hne,hs,hs.symm ▸ hl,c,u,hc,hu,hseg,h0,h1,hlen.trans (congrArg _ hs.symm),?_⟩
  have he : systole Γ = dist (u 1) (u 0) := by rw [h1,h0,hs]
  rw [he]
  apply circle_of_shortest hu hseg g (by rw [h0,h1])
  rw [h1,h0]
  exact hmin

end Sys

open Sys
variable {Γ : Lattice}

theorem systole_pos (cl : ClosedSurface Γ) : 0 < systole Γ := by
  obtain ⟨_,_,hne,he,_⟩ := shortest cl
  exact he.symm ▸ dist_pos.mpr hne

theorem systole_le_move (cl : ClosedSurface Γ) (g : Γ) (z : ℍ) (hne : g • z ≠ z) :
    systole Γ ≤ dist (g • z) z := by
  obtain ⟨_,_,_,_,hl,_⟩ := shortest cl
  obtain ⟨c,_,hc,_,_,_,_,he⟩ := displacement_loop cl g z hne
  exact hl.2 ⟨dist_nonneg,_,c,hc,he⟩

theorem longMoves_iff_systole (cl : ClosedSurface Γ) (R : ℝ) :
    LongMoves Γ R ↔ R < systole Γ := by
  constructor
  · intro h
    obtain ⟨g,z,hne,he,_⟩ := shortest cl
    rw [he]
    exact h g.val g.property z hne
  · intro h g hg z hz
    exact h.trans_le (systole_le_move cl ⟨g,hg⟩ z hz)

theorem systole_le_loop (cl : ClosedSurface Γ) {x : OrbitSurface Γ}
    {c : Path x x} (hc : Essential c) : ENNReal.ofReal (systole Γ) ≤ length Γ c := by
  obtain ⟨u,g,_,_,hne,hl⟩ := essential_move cl hc
  exact (ENNReal.ofReal_le_ofReal (systole_le_move cl g (u 0) hne)).trans hl

end Selberg
