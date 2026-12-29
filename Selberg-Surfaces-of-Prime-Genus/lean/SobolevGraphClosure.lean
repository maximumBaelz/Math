import SobolevGraphData

/-! Closure of the smooth mean-zero graph in three copies of the coordinate
L² space. The quotient requires nonzero mass only after taking this closure. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace Fill.Q.Sobolev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def smoothGraph (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) : Set (Triple μ) :=
  {p | ∃ u ∈ P, Represents d a u p ∧ ⟪root d, p.1⟫ = 0}

def H1 (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) : Set (Triple μ) :=
  closure (smoothGraph d a P)

theorem H1_closed (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) :
    IsClosed (H1 d a P) := isClosed_closure

instance (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) : CompleteSpace ↥(H1 d a P) := by
  have : IsClosed (H1 d a P) := H1_closed d a P
  exact IsClosed.completeSpace_coe

variable {d : Area μ} {a : Frame Ω} {P : Set (Ω → ℝ)} {p : Triple μ}

theorem approximating (h : p ∈ H1 d a P) :
    ∃ v : ℕ → Triple μ, (∀ i, v i ∈ smoothGraph d a P) ∧ Tendsto v atTop (𝓝 p) :=
  mem_closure_iff_seq_limit.mp h

theorem mean_zero (h : p ∈ H1 d a P) : ⟪root d, p.1⟫ = 0 := by
  have hc : IsClosed {q : Triple μ | ⟪root d, q.1⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_fst) continuous_const
  apply closure_minimal _ hc h
  rintro _ ⟨_,_,_,hm⟩
  exact hm

theorem mass_continuous : Continuous (mass : Triple μ → ℝ) :=
  continuous_fst.norm.pow 2

theorem dirichlet_continuous : Continuous (dirichlet : Triple μ → ℝ) :=
  (continuous_snd.fst.norm.pow 2).add (continuous_snd.snd.norm.pow 2)

theorem mass_pos (hn : p.1 ≠ 0) : 0 < mass p :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)

def graphQuotients (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) : Set ℝ :=
  {r | ∃ p ∈ H1 d a P, p.1 ≠ 0 ∧ dirichlet p / mass p = r}

def graphGap (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) : ℝ :=
  sInf (graphQuotients d a P)

theorem gap_on_graph (h : p ∈ H1 d a P) : gap d a P * mass p ≤ dirichlet p := by
  have hc : IsClosed {q : Triple μ | gap d a P * mass q ≤ dirichlet q} :=
    isClosed_le (continuous_const.mul mass_continuous) dirichlet_continuous
  apply closure_minimal _ hc h
  rintro q ⟨u,hu,hr,hm⟩
  change gap d a P * mass q ≤ dirichlet q
  by_cases hn : q.1 = 0
  · simp only [mass, hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, dirichlet]
    positivity
  · rw [hr.mass_eq, hr.energy_eq]
    exact by_definition (hr.test hu hm hn)

theorem quotients_subset (hc : MeasurableClass μ a P) :
    quotients d a P ⊆ graphQuotients d a P := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨p,hp⟩ := represent_test hc hu
  have hn : p.1 ≠ 0 := by
    intro hz
    have h := hu.norm
    rw [← hp.mass_eq, mass, hz, norm_zero] at h
    norm_num at h
  exact ⟨p, subset_closure ⟨u, hu.mem, hp, hp.mean_pair.2.trans hu.zero⟩, hn,
    by rw [hp.mass_eq,hp.energy_eq]⟩

/-- Every admissible graph point is a strong L² limit of smooth tests with
nonzero mass, and the corresponding Rayleigh quotients converge. -/
theorem approximate_quotient (hp : p ∈ H1 d a P) (hn : p.1 ≠ 0) :
    ∃ v : ℕ → Triple μ, Tendsto v atTop (𝓝 p) ∧
      (∀ᶠ i in atTop, ∃ u, Test d a P u ∧ Represents d a u (v i)) ∧
      Tendsto (fun i => dirichlet (v i) / mass (v i)) atTop (𝓝 (dirichlet p / mass p)) := by
  obtain ⟨v,hv,ht⟩ := approximating hp
  refine ⟨v,ht,?_,(dirichlet_continuous.continuousAt.tendsto.comp ht).div
    (mass_continuous.continuousAt.tendsto.comp ht) (mass_pos hn).ne'⟩
  have h₁ : Tendsto (fun i => (v i).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp ht
  filter_upwards [h₁.eventually (isOpen_ne.mem_nhds hn)] with i hi
  obtain ⟨u,hu,hr,hm⟩ := hv i
  exact ⟨u,hr.test hu hm hi,hr⟩

theorem graphGap_eq (hc : MeasurableClass μ a P) : graphGap d a P = gap d a P := by
  have hs := quotients_subset (d := d) hc
  have hlow : ∀ r ∈ graphQuotients d a P, gap d a P ≤ r := by
    rintro _ ⟨p,hp,hn,rfl⟩
    exact (le_div_iff₀ (mass_pos hn)).mpr (gap_on_graph hp)
  by_cases h : (quotients d a P).Nonempty
  · exact le_antisymm (csInf_le_csInf ⟨_,hlow⟩ h hs) (le_csInf (h.mono hs) hlow)
  · have e : graphQuotients d a P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨p,hp,hn,_⟩
      obtain ⟨_,_,he,_⟩ := approximate_quotient hp hn
      obtain ⟨_,u,hu,_⟩ := he.exists
      exact h ⟨_,u,hu,rfl⟩
    rw [graphGap,gap,e,Set.not_nonempty_iff_eq_empty.mp h]

end Fill.Q.Sobolev
