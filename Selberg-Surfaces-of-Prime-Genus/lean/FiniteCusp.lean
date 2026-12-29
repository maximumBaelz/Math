import FiniteCuspTail
import Interior
import TwistedHecke
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! Finite sampling of bounded cuspidal eigenfunctions.

The values on a Euclidean net in the truncated modular domain determine
the form, once those values are taken in each of finitely many charts.
Vanishing on the samples halves any uniform bound, including the supremum. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Lift.Slash

open UpperHalfPlane Set ModularGroup CongruenceSubgroup
open scoped MatrixGroups
variable {M : ℕ} {μ C B : ℝ}

/-- Euclidean nets suffice because the modular domain stays above height 1/2. -/
private theorem compact_net (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (truncatedFundamentalDomain R),
      ∀ z ∈ truncatedFundamentalDomain R, ∃ p : s, ‖(z : ℂ) - p.val.val‖ < r := by
  let U (p : truncatedFundamentalDomain R) :=
    UpperHalfPlane.coe ⁻¹' Metric.ball (p.val : ℂ) r
  have ho : ∀ p, IsOpen (U p) := fun _ => Metric.isOpen_ball.preimage continuous_coe
  have hc : truncatedFundamentalDomain R ⊆ ⋃ p, U p :=
    fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self hr⟩
  obtain ⟨s,hs⟩ := (isCompact_truncatedFundamentalDomain R).elim_finite_subcover U ho hc
  refine ⟨s,fun z hz => ?_⟩
  obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp (hs hz)
  refine ⟨⟨p,hp⟩,?_⟩
  change (z : ℂ) ∈ Metric.ball (p.val : ℂ) r at hzp
  rwa [Metric.mem_ball, dist_eq_norm] at hzp

private theorem im_ge_half {z : ℍ} (hz : z ∈ fd) : 1/2 ≤ z.im := by
  nlinarith [three_le_four_mul_im_sq_of_mem_fd hz, z.im_pos]

/-- Use inverses of the chosen coset representatives to act on the modular domain. -/
private abbrev Charts (M : ℕ) := SL(2,ℤ) ⧸ Gamma1 M

private theorem in_chart (v : eigenspace M μ) (x : ℍ) :
    ∃ (q : Charts M) (z : ℍ), z ∈ fd ∧ v.val x = v.val (q.out⁻¹ • z : ℍ) := by
  obtain ⟨g,hg⟩ := exists_smul_mem_fd x
  let q : Charts M := QuotientGroup.mk g
  have hq : q.out⁻¹ * g ∈ Gamma1 M := QuotientGroup.eq.mp (Quotient.out_eq q)
  obtain ⟨_,hd,hc⟩ := (Gamma1_mem _ _).mp hq
  have hi : gammaOne M (q.out⁻¹ * g) := gamma_iff.mpr ⟨hc,by simpa using hd⟩
  refine ⟨q,g • x,hg,?_⟩
  rw [← mul_smul, v.property.2.1 _ hi]

private theorem chart_half_bound (h : GradientControl μ C) (hM : 0 < M)
    (v : eigenspace M μ) (hb : ∀ z : ℍ, ‖v.val z‖ ≤ B)
    (s : Finset (truncatedFundamentalDomain (2 * C * M)))
    (hs : ∀ z ∈ truncatedFundamentalDomain (2 * C * M),
      ∃ p : s, ‖(z : ℂ) - p.val.val‖ < 1/(4*C))
    (g : SL(2,ℤ)) (hv : ∀ p : s, v.val (g • p.val.val : ℍ) = 0)
    {z : ℍ} (hz : z ∈ fd) : ‖v.val (g • z : ℍ)‖ ≤ B/2 := by
  have hB := (norm_nonneg _).trans (hb z)
  have hC := h.pos
  by_cases ht : z.im ≤ 2 * C * M
  · obtain ⟨p,hp⟩ := hs z ⟨hz,ht⟩
    have hi := h.lipschitz v.property.1.sm v.property.1.eig hb g
      (by norm_num : (0 : ℝ) < 1/2) (im_ge_half hz) (im_ge_half p.val.property.1)
    rw [hv p, sub_zero] at hi
    calc
      _ ≤ _ := hi
      _ ≤ C * B / (1/2) * (1/(4*C)) := mul_le_mul_of_nonneg_left hp.le (by positivity)
      _ = B/2 := by field_simp; ring
  · apply (h.cusp_decay hM v hb g z).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ z.im_pos]
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge ht) hB]

/-- Under an interior estimate, finite samples of the forms determine the entire eigenspace. -/
theorem finite_samples (hM : 0 < M) (h : GradientAtI μ) :
    ∃ (ι : Type) (_ : Finite ι) (sample : ι → ℍ),
      ∀ v : eigenspace M μ, (∀ i, v.val (sample i) = 0) → v = 0 := by
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨C,hC⟩ := h.transport
  have hc := hC.pos
  obtain ⟨s,hs⟩ := compact_net (2 * C * M) (by positivity : 0 < 1/(4*C))
  refine ⟨Charts M × ↥s, inferInstance, fun i => i.1.out⁻¹ • i.2.val.val, ?_⟩
  intro v hv
  let B := ⨆ x : ℍ, ‖v.val x‖
  obtain ⟨b,Hb⟩ := v.property.1.bd
  have bdd : BddAbove (range fun x : ℍ => ‖v.val x‖) := by
    exact ⟨b, by rintro _ ⟨x,rfl⟩; exact Hb x⟩
  have hb : ∀ x : ℍ, ‖v.val x‖ ≤ B := le_ciSup bdd
  have hhalf : B ≤ B/2 := by
    apply ciSup_le
    intro x
    obtain ⟨q,z,hz,heq⟩ := in_chart v x
    rw [heq]
    exact chart_half_bound hC hM v hb s hs q.out⁻¹ (fun p => hv (q,p)) hz
  by_contra hn
  obtain ⟨z,hz⟩ := (eigenspace_nonzero v hn).1.2.1
  linarith [norm_pos_iff.mpr hz,hb z]

/-- Finite-dimensionality at fixed positive level and fixed eigenvalue. -/
theorem finite_of_gradient (hM : 0 < M) (h : GradientAtI μ) :
    FiniteDimensional ℂ (eigenspace M μ) := by
  obtain ⟨ι,hι,sample,hs⟩ := finite_samples hM h
  let L : eigenspace M μ →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun v i => v.val (sample i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact FiniteDimensional.of_injective L
    ((injective_iff_map_eq_zero L).mpr fun v hv => hs v (fun i => congrFun hv i))

/-- The cusp eigenspace is finite-dimensional for every real eigenvalue. -/
theorem eigenspace_finite (hM : 0 < M) (μ : ℝ) :
    FiniteDimensional ℂ (eigenspace M μ) :=
  finite_of_gradient hM (gradientAtI μ)

/-- The canonical Hecke space requires no spectral finiteness assumption. -/
theorem space_nonempty (hM : 0 < M) (μ : ℝ) : Nonempty (Space M μ) := by
  let := eigenspace_finite hM μ
  exact ⟨heckeSpace M μ⟩

end Fill.Lift.Slash
