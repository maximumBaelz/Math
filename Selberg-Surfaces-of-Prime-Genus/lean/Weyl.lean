import Geometry
set_option autoImplicit false
noncomputable section
namespace Selberg
open Set Filter Topology

/-- A spectral list with no finite accumulation point. Enumeration need
not respect size. Zero modes are excluded from S, but allowed in the list. -/
def Exhausts (S : Set ℝ) (a : ℕ → ℝ) : Prop :=
  Tendsto a atTop atTop ∧ S = Set.range a ∩ Set.Ioi 0

theorem least_of_exhausts {S : Set ℝ} {a : ℕ → ℝ} (h : Exhausts S a) :
    ∃ r, IsLeast S r := by
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨n,hn⟩ := (ha.eventually (eventually_gt_atTop 0)).exists
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ha.eventually (eventually_gt_atTop (a n)))
  let t := (Set.Iio k).image a ∩ Set.Ioi 0
  have ht : t.Finite := ((Set.finite_Iio k).image a).inter_of_left _
  have hnk : n < k := lt_of_not_ge fun h => (lt_irrefl (a n)) (hk n h)
  have hne : a n ∈ t := ⟨⟨n,hnk,rfl⟩,hn⟩
  obtain ⟨r,hr₀,hr₁⟩ := Set.exists_min_image t id ht ⟨a n,hne⟩
  have hr : IsLeast t r := ⟨hr₀,fun {x} hx => hr₁ x hx⟩
  obtain ⟨⟨j,_,ej⟩,hj⟩ := hr.1
  refine ⟨r,⟨⟨j,ej⟩,hj⟩,?_⟩
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  rcases lt_or_ge i k with hl|hl
  · exact hr.2 ⟨⟨i,hl,rfl⟩,hi⟩
  exact (hr.2 hne).trans (hk i hl).le

def CompactSpectrum : Prop :=
  ∀ Γ : Lattice, ClosedSurface Γ → ∃ a, Exhausts (PosSpectrum Γ) a

theorem first_of_discrete (h : CompactSpectrum) : FirstExists := by
  intro Γ hc
  obtain ⟨a,ha⟩ := h Γ hc
  exact least_of_exhausts ha

end Selberg

