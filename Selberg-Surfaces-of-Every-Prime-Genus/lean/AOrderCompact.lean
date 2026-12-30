import AOrderPacking
import AOrderColours

/-! Cocompactness from finite covolume and quaternion arithmetic.

Near the identity, integral trace excludes all unipotents except 1.
The same argument after colouring modulo 5 gives bounded multiplicity
uniformly over all centres of hyperbolic balls. The packing bound then
closes the compactness argument, even for the orbifold cases. -/

set_option autoImplicit false
noncomputable section
namespace Selberg
open Set MeasureTheory Metric UpperHalfPlane Matrix Filter
open scoped MatrixGroups Pointwise Topology

namespace BallPacking

/-- Any sufficiently small fixed radius works uniformly in Γ. -/
theorem small_radius : ∃ r : ℝ, 0 < r ∧ 2 * Real.cosh r < 3 := by
  have hc : Continuous (fun x => 2 * Real.cosh x) :=
    continuous_const.mul Real.continuous_cosh
  have ev : ∀ᶠ x : ℝ in 𝓝 0, 2 * Real.cosh x < 3 :=
    (hc.tendsto 0).eventually_lt_const (by norm_num)
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  exact (hpos.and (ev.filter_mono nhdsWithin_le_nhds)).exists

theorem trace_near_identity {g : SL(2, ℝ)} {z x : ℍ} {r : ℝ}
    (hr : 2 * Real.cosh r < 3) (hx : x ∈ ball z r) (hg : g • x ∈ ball z r)
    (ht : ∃ t : ℤ, g.val.trace = 2 + 5 * (t : ℝ)) : g.val.trace = 2 := by
  have hd : dist (g • x) x / 2 < r := by
    have dh := dist_triangle (g • x) z x
    rw [dist_comm z x] at dh
    linarith [mem_ball.mp hx, mem_ball.mp hg]
  have hcos : Real.cosh (dist (g • x) x / 2) ≤ Real.cosh r := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ dist (g • x) x / 2)]
    exact hd.le.trans (le_abs_self r)
  have he := trace_displacement (SpecialLinearGroup.mapGL ℝ g) (by simp) x
  change |g.val.trace| ≤ 2 * Real.cosh (dist (g • x) x / 2) at he
  have hlt : |g.val.trace| < 3 := lt_of_le_of_lt he (by linarith)
  obtain ⟨t, ht⟩ := ht
  rw [ht] at hlt
  have hint : |2 + 5*t| < 3 := by exact_mod_cast hlt
  rw [abs_lt] at hint
  have ht0 : t = 0 := by omega
  norm_num [ht, ht0]

end BallPacking

variable {Q : Family} {q r : ℕ} {Γ : Lattice}

/-- No cocompactness input is needed once an area formula is available. -/
theorem OrderModels.compact (h : OrderModels Q) (hΓ : Q q r Γ)
    {a : ℝ} (ha : Area Γ a) : CompactSpace (OrbitSurface Γ) := by
  obtain ⟨hc, n, c, hc'⟩ := h.colours hΓ
  obtain ⟨ρ, hρ, hρ'⟩ := BallPacking.small_radius
  apply BallPacking.compact_of_packing c hρ _ ha
  intro z g k hck hinter
  obtain ⟨w, hgw, hkw⟩ := hinter
  obtain ⟨v, hv, ev⟩ := mem_smul_set.mp hgw
  obtain ⟨u, hu, eu⟩ := mem_smul_set.mp hkw
  have hm : (g.val⁻¹ * k.val) • u ∈ ball z ρ := by
    rw [mul_smul, eu, ← ev, inv_smul_smul]
    exact hv
  have et := BallPacking.trace_near_identity hρ' hu hm (hc' g k hck)
  have ei := h.trace_two hΓ _ (Γ.mul_mem (Γ.inv_mem g.property) k.property) et
  exact Subtype.ext (inv_mul_eq_one.mp ei)

/-- Arithmetic existence alone, without either discreteness or compactness. -/
def OrderExistence (Q : Family) : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r → ∃ Γ : Lattice, Q q r Γ

theorem OrderModels.construction (h : OrderModels Q) (ex : OrderExistence Q)
    (vol : VolumeInput Q) : Construction Q := by
  intro q r hq hr hne
  obtain ⟨Γ, hΓ⟩ := ex q r hq hr hne
  exact ⟨Γ, hΓ, h.discrete hΓ, h.compact hΓ (vol q r Γ hq hr hne hΓ)⟩

theorem order_construction (ex : OrderExistence orderFamily)
    (vol : VolumeInput orderFamily) : Construction orderFamily :=
  order_models.construction ex vol

end Selberg

