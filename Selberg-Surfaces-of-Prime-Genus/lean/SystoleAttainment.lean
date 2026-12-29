import SystoleMetric
import SystoleGeodesic

/-!
# Attainment of the least positive displacement

Compactness bounds the representative needed in each orbit. Proper
discontinuity then leaves only finitely many possible group elements
below any fixed distance bound on these representatives.
-/

set_option autoImplicit false
noncomputable section
open Set Topology UpperHalfPlane Metric
namespace Selberg.Sys
variable {Γ : Lattice}

theorem compact_representatives (cl : ClosedSurface Γ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : OrbitSurface Γ,
      ∃ z ∈ closedBall UpperHalfPlane.I R, project Γ z = x := by
  let _ := cl.compact
  let _ := quotientMetric cl
  let o := project Γ UpperHalfPlane.I
  obtain ⟨r,hr⟩ := (isCompact_univ (X := OrbitSurface Γ)).isBounded.subset_closedBall o
  have h0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp (hr (mem_univ o)))
  refine ⟨r+1,by linarith,?_⟩
  intro x
  have h1 : separation o x ≤ r :=
    (dist_comm o x).trans_le (mem_closedBall.mp (hr (mem_univ x)))
  by_contra! hn
  have h2 : r+1 ≤ separation o x := by
    apply le_separation UpperHalfPlane.I
    intro w hw
    by_contra! hlt
    exact hn w (mem_closedBall.mpr ((dist_comm _ _).trans_le hlt.le)) hw
  linarith

lemma moves_origin (cl : ClosedSurface Γ) :
    ∃ g : Γ, g • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
  obtain ⟨R,hR,h⟩ := compact_representatives cl
  let z := vertical 0 (R+1)
  have he : vertical 0 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [vertical]
  have ht : dist z UpperHalfPlane.I = R+1 := by
    rw [← he,(vertical_iso 0).dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg (by linarith)]
  obtain ⟨w,hw,heq⟩ := h (project Γ z)
  obtain ⟨g,rfl⟩ := project_eq.mp heq
  refine ⟨g,?_⟩
  intro hfix
  have h' : g • z = z := cl.smooth _ g.property _ hfix z
  rw [h',mem_closedBall,ht] at hw
  linarith

def candidates (Γ : Lattice) (R M : ℝ) : Set Γ :=
  {g | ∃ z ∈ closedBall UpperHalfPlane.I R, g • z ≠ z ∧ dist (g • z) z ≤ M}

lemma candidates_finite (cl : ClosedSurface Γ) (R M : ℝ) : (candidates Γ R M).Finite := by
  let _ := cl.proper
  apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_closedBall UpperHalfPlane.I R) (isCompact_closedBall UpperHalfPlane.I (M+R))).subset
  rintro g ⟨z,hz,_,hle⟩
  exact ⟨g • z, ⟨z,hz,rfl⟩, mem_closedBall.mpr ((dist_triangle _ z _).trans
    (add_le_add hle (mem_closedBall.mp hz)))⟩

/-- A minimizing pair and the comparison with every nontrivial displacement. -/
theorem minimum_move (cl : ClosedSurface Γ) :
    ∃ (g : Γ) (z : ℍ), g • z ≠ z ∧
      ∀ (a : Γ) (w : ℍ), a • w ≠ w → dist (g • z) z ≤ dist (a • w) w := by
  obtain ⟨R,hR,hrep⟩ := compact_representatives cl
  obtain ⟨g₀,hg₀⟩ := moves_origin cl
  let o := UpperHalfPlane.I
  let M := dist (g₀ • o) o
  let K := closedBall o R
  let C := candidates Γ R M
  let f (p : Γ × ℍ) := dist (p.1 • p.2) p.2
  have ho : o ∈ K := mem_closedBall_self hR
  have hc : (g₀,o) ∈ C ×ˢ K := ⟨⟨o,ho,hg₀,le_rfl⟩,ho⟩
  have hk : IsCompact (C ×ˢ K) :=
    (candidates_finite cl R M).isCompact.prod (isCompact_closedBall _ _)
  have hcont : Continuous f := (continuous_fst.smul continuous_snd).dist continuous_snd
  obtain ⟨⟨g,z⟩,hm,hmin⟩ := hk.exists_isMinOn ⟨_,hc⟩ hcont.continuousOn
  obtain ⟨_,_,hg,_⟩ := hm.1
  refine ⟨g,z,moves_everywhere cl g hg z,?_⟩
  intro a w hw
  by_cases h : dist (a • w) w ≤ M
  · obtain ⟨u,hu,he⟩ := hrep (project Γ w)
    obtain ⟨b,rfl⟩ := project_eq.mp he
    let k : Γ := b*a*b⁻¹
    have heq : dist (k • (b • w)) (b • w) = dist (a • w) w := by
      rw [show k • (b • w) = b • (a • w) by simp [k,mul_smul],action_dist]
    have hne : k • (b • w) ≠ b • w := dist_pos.mp (heq.symm ▸ dist_pos.mpr hw)
    have hmem : (k,b • w) ∈ C ×ˢ K :=
      ⟨⟨_,hu,hne,heq.trans_le h⟩,hu⟩
    exact (hmin hmem).trans_eq heq
  · exact (hmin hc).trans (le_of_not_ge h)

end Selberg.Sys
