import Displacement
import Mathlib.MeasureTheory.Measure.Continuity

/-! A packing argument for finite-area upper half-plane quotients.
We allow nontrivial stabilizers. A finite colouring such that same-colour
translates of small balls are disjoint gives the needed uniform bound on
local multiplicity, without a freeness assumption. -/

set_option autoImplicit false
noncomputable section
namespace Selberg
namespace BallPacking
open Set MeasureTheory Metric UpperHalfPlane Matrix Filter
open scoped MatrixGroups Pointwise NNReal ENNReal Topology

theorem smul_volume (g : SL(2, ℝ)) (U : Set ℍ) : volume (g • U) = volume U :=
  measure_smul volume (SpecialLinearGroup.mapGL ℝ g) U

theorem ball_volume (z : ℍ) (r : ℝ) : volume (ball z r) = volume (ball I r) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) I z
  rw [← Metric.smul_ball, smul_volume]

/-- Hyperbolic area is positive on every ball of positive radius. -/
theorem ball_positive (z : ℍ) {r : ℝ} (hr : 0 < r) :
    0 < volume (ball z r) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  let S := UpperHalfPlane.coe '' ball z r
  let f : ℂ → ℝ≥0∞ := fun w => ↑((1 / ‖w.im‖₊) ^ 2 : NNReal)
  have hf : Measurable f := by unfold f; fun_prop
  apply (setLIntegral_pos_iff hf).mpr
  have hs : S ⊆ Function.support f := by
    rintro _ ⟨w, _, rfl⟩
    change (↑((1 / ‖w.im‖₊) ^ 2 : NNReal) : ℝ≥0∞) ≠ 0
    simp [w.im_ne_zero]
  rw [inter_eq_self_of_subset_right hs]
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).measure_pos volume
    ((nonempty_ball.mpr hr).image _)

theorem tail_small {F : Set ℍ} (hm : MeasurableSet F) (hf : volume F ≠ ⊤)
    (k : ℕ) {v : ℝ≥0∞} (hv : 0 < v) :
    ∃ N : ℕ, (k : ℝ≥0∞) * volume (F \ closedBall I (N : ℝ)) < v := by
  let E : ℕ → Set ℍ := fun n => F \ closedBall I (n : ℝ)
  have hE : ∀ n, NullMeasurableSet (E n) volume :=
    fun n => (hm.diff measurableSet_closedBall).nullMeasurableSet
  have hmono : Antitone E := by
    intro m n hmn z hz
    exact ⟨hz.1, fun h => hz.2 (closedBall_subset_closedBall (by exact_mod_cast hmn) h)⟩
  have h0 : (⋂ n, E n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z I)
    exact ((mem_iInter.mp hz) n).2 (mem_closedBall.mpr hn.le)
  have ht := tendsto_measure_iInter_atTop hE hmono
    (show ∃ n, volume (E n) ≠ ⊤ from ⟨0, measure_ne_top_of_subset sdiff_subset hf⟩)
  rw [h0, measure_empty] at ht
  have hk := ENNReal.Tendsto.const_mul ht (Or.inr (ENNReal.natCast_ne_top k))
  rw [mul_zero] at hk
  exact (hk.eventually_lt_const hv).exists

variable {Γ : Lattice} {ι : Type} [Fintype ι]

/-- Each colour can use at most the entire available area of the target set.
The same group element may have a stabilizer on ℍ, but distinct elements
of the same colour cannot send the given ball to overlapping sets. -/
theorem packing_bound [Countable Γ] (c : Γ → ι) (B E : Set ℍ) (ho : IsOpen B)
    (hm : MeasurableSet E)
    (sep : ∀ g h : Γ, c g = c h → (g.val • B ∩ h.val • B).Nonempty → g = h)
    (cover : ∀ z ∈ B, ∃ g : Γ, g.val • z ∈ E) :
    volume B ≤ (Fintype.card ι : ℝ≥0∞) * volume E := by
  let S : Γ → Set ℍ := fun g => E ∩ g.val • B
  let T : ι → Set ℍ := fun i => ⋃ g : {g : Γ // c g = i}, (g.val.val)⁻¹ • S g.val
  have sub : B ⊆ ⋃ i, T i := by
    intro z hz
    obtain ⟨g, hg⟩ := cover z hz
    refine mem_iUnion.mpr ⟨c g, mem_iUnion.mpr ⟨⟨g, rfl⟩, ?_⟩⟩
    exact mem_smul_set.mpr ⟨g.val • z, ⟨hg, smul_mem_smul_set hz⟩, inv_smul_smul _ _⟩
  have hT (i : ι) : volume (T i) ≤ volume E := by
    let A := {g : Γ // c g = i}
    have dis : Pairwise fun g h : A => Disjoint (S g.val) (S h.val) := by
      intro g h ne
      apply disjoint_left.mpr
      intro z hz hz'
      exact ne (Subtype.ext (sep g.val h.val (g.property.trans h.property.symm)
        ⟨z, hz.2, hz'.2⟩))
    have meas : ∀ g : A, MeasurableSet (S g.val) :=
      fun g => hm.inter (ho.smul g.val.val).measurableSet
    calc
      _ ≤ ∑' g : A, volume ((g.val.val)⁻¹ • S g.val) := measure_iUnion_le _
      _ = ∑' g : A, volume (S g.val) := by simp_rw [smul_volume]
      _ = volume (⋃ g : A, S g.val) := (measure_iUnion dis meas).symm
      _ ≤ volume E := measure_mono (iUnion_subset fun _ => inter_subset_left)
  calc
    _ ≤ volume (⋃ i, T i) := measure_mono sub
    _ ≤ ∑ i, volume (T i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, volume E := Finset.sum_le_sum fun i _ => hT i
    _ = _ := by simp


/-- If the quotient has a finite-area measurable cover and uniform local
multiplicity, one compact ball already projects onto the entire quotient. -/
theorem compact_of_packing [Countable Γ] (c : Γ → ι) {r : ℝ} (hr : 0 < r)
    (sep : ∀ z : ℍ, ∀ g h : Γ, c g = c h →
      (g.val • ball z r ∩ h.val • ball z r).Nonempty → g = h)
    {a : ℝ} (area : Area Γ a) : CompactSpace (OrbitSurface Γ) := by
  obtain ⟨F, hF, hf, _, cover⟩ := area
  obtain ⟨N, hN⟩ := tail_small hF hf (Fintype.card ι) (ball_positive I hr)
  let π : ℍ → OrbitSurface Γ := Quotient.mk _
  have eq : π '' closedBall I ((N : ℝ) + r) = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective w
    have near : ∃ g : Γ, g.val • z ∈ closedBall I ((N : ℝ) + r) := by
      by_contra hn
      push Not at hn
      have land : ∀ u ∈ ball z r, ∃ g : Γ, g.val • u ∈ F \ closedBall I (N : ℝ) := by
        intro u hu
        obtain ⟨_, ⟨hs, g, rfl⟩, _⟩ := cover u
        refine ⟨g, hs, ?_⟩
        intro he
        apply hn g
        apply mem_closedBall.mpr
        apply (dist_triangle (g.val • z) (g.val • u) I).trans
        have hi : dist (g.val • z) (g.val • u) = dist z u :=
          (IsIsometricSMul.isometry_smul ℍ g.val).dist_eq z u
        rw [hi, dist_comm z u, add_comm]
        exact add_le_add (mem_closedBall.mp he) (mem_ball.mp hu).le
      have he := packing_bound c (ball z r) _ isOpen_ball
        (hF.diff measurableSet_closedBall) (sep z) land
      rw [ball_volume z] at he
      exact hN.not_ge he
    obtain ⟨g, hg⟩ := near
    exact ⟨g.val • z, hg, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)⟩
  apply isCompact_univ_iff.mp
  rw [← eq]
  exact (isCompact_closedBall _ _).image (continuous_quotient_mk' (s := MulAction.orbitRel Γ ℍ))

end BallPacking
end Selberg

