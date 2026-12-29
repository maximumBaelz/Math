import Invariance
import Convergence
import Disk
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill


open UpperHalfPlane Matrix ModularGroup Rows
open scoped MatrixGroups
namespace Surface

abbrev G := SL(2, ℤ)
abbrev X := Quotient (MulAction.orbitRel G ℍ)
def pr : ℍ → X := Quotient.mk (MulAction.orbitRel G ℍ)
theorem pr_cont : Continuous pr := continuous_quotient_mk'
theorem pr_smul (g : G) (z : ℍ) : pr (g • z) = pr z :=
  Quotient.sound (show MulAction.orbitRel G ℍ (g • z) z from ⟨g,rfl⟩)

theorem representatives (p : X) : ∃ z : ℍ, pr z = p ∧ z ∈ fd := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep p
  obtain ⟨g,h⟩ := exists_smul_mem_fd z
  exact ⟨g • z,pr_smul g z,h⟩

def rep (p : X) := (representatives p).choose
theorem section_eq (p : X) : pr (rep p) = p := (representatives p).choose_spec.1
theorem good (p : X) : rep p ∈ fd := (representatives p).choose_spec.2

theorem height {z : ℍ} (h : z ∈ fd) : 1/2 < z.im := by
  nlinarith [three_le_four_mul_im_sq_of_mem_fd h, z.im_pos]

theorem cont_E : Continuous E := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨g,hg⟩ := exists_smul_mem_fd z
  have ht : ContinuousAt E (g • z : ℍ) := by
    apply (cont_series _ (height hg).le).congr
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds (height hg))] with w hw
    exact (represented w (le_of_lt hw)).symm
  have ha : Continuous (fun w : ℍ => (g • w : ℍ)) :=
    continuous_const_smul (g.mapGL ℝ)
  have hh := ht.comp (x := z) ha.continuousAt
  simpa only [Function.comp_def,Rows.modular] using hh

theorem compat (a b : ℍ) (hab : MulAction.orbitRel G ℍ a b) : E a = E b := by
  obtain ⟨g,rfl⟩ := hab
  exact Rows.modular g b

def base : X → ℝ := Quotient.lift E compat
theorem at_pr (z : ℍ) : base (pr z) = E z := rfl
theorem base_cont : Continuous base := cont_E.quotient_lift _
theorem series_rep (p : X) : base p = series (rep p).re (rep p).im := by
  have h := represented (rep p) (height (good p)).le
  exact (congrArg base (section_eq p)).symm.trans h

theorem above (p : X) : (rep p).im^2 ≤ base p := by
  rw [series_rep]
  exact majorizes _ (height (good p)).le

theorem floor_bound (p : X) : 3/4 ≤ base p :=
  le_trans (by linarith [three_le_four_mul_im_sq_of_mem_fd (good p)]) (above p)

theorem compact_base (r : ℝ) : IsCompact {p | base p ≤ r} := by
  apply ((isCompact_truncatedFundamentalDomain (Real.sqrt r)).image pr_cont).of_isClosed_subset
    (isClosed_le base_cont continuous_const)
  intro p hp
  exact ⟨rep p,⟨good p,Real.le_sqrt_of_sq_le ((above p).trans hp)⟩, section_eq p⟩

def minimum : ℝ := ⨅ p, base p

theorem least : IsLeast (range base) minimum := by
  let o := pr UpperHalfPlane.I
  obtain ⟨p,hp,hmin⟩ := (compact_base (base o)).exists_isMinOn ⟨o,le_refl (base o)⟩ base_cont.continuousOn
  have h (x : X) : base p ≤ base x := by
    by_cases h : base x ≤ base o
    · exact hmin (show x ∈ {p | base p ≤ base o} from h)
    · exact le_trans (show base p ≤ base o from hp) (le_of_not_ge h)
  have e : minimum = base p := le_antisymm
    (ciInf_le (show BddBelow (range base) from ⟨3/4,by rintro _ ⟨a,rfl⟩; exact floor_bound a⟩) p)
    (le_ciInf h)
  rw [e]
  exact ⟨⟨p,rfl⟩,by rintro _ ⟨a,rfl⟩; exact h a⟩

theorem min_ge : 3/4 ≤ minimum := by
  obtain ⟨p,hp⟩ := least.1
  exact hp ▸ floor_bound p

def constant := 4*π^2*minimum/135

theorem constant_pos : 0 < constant := by
  have h : 0 < minimum := by linarith [min_ge]
  unfold constant
  positivity

theorem evaluation : 135*constant/(4*π^2) = minimum := by
  unfold constant
  have := Real.pi_pos
  field_simp

end Surface
end Fill

