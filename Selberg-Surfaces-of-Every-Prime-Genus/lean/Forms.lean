import Tiles
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

theorem metric_gain {N : ℕ} {F : X → ℝ} (hn : 7 ≤ N) (h : Uniformized N F) :
    1+45*constant/(N:ℝ)^2 < metric F :=
  let H := metric_lower (buildLevel (by omega) h) hn constant_pos
  H.1.trans_le H.2

theorem pi_bound : π^2 ≤ 45 * constant := by
  unfold constant
  linarith [mul_le_mul_of_nonneg_left min_ge (sq_nonneg π)]

theorem explicit_gain {N : ℕ} {F : X → ℝ} (hn : 7 ≤ N) (h : Uniformized N F) :
    1+π^2/(N:ℝ)^2 < metric F := by
  apply lt_of_le_of_lt _ (metric_gain hn h)
  exact add_le_add_right (div_le_div_of_nonneg_right pi_bound (sq_nonneg _)) _

variable (μ : Measure ℍ) [IsFiniteMeasure μ] [NeZero μ]

omit [IsFiniteMeasure μ] in
theorem positive_area {f : ℍ → ℝ} (hp : ∀ x, 0 < f x)
    (hi : Integrable f μ) : 0 < ∫ z, f z ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi,
    Function.support_eq_univ (fun x => (hp x).ne')]
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ)

def cuspArea : Area μ :=
  ⟨fun _ => 1,fun _ => zero_lt_one,integrable_const _,
    positive_area μ (fun _ => zero_lt_one) (integrable_const _)⟩

def ratio (F : X → ℝ) (z : ℍ) := Real.exp (-(2 * F (pr z)))

variable {N : ℕ} {F : X → ℝ}

theorem ratio_bound (hn : 7 ≤ N) (h : Uniformized N F) (z : ℍ) :
    metric F * ratio F z ≤ 1 ∧ ratio F z ≤ 1 := by
  have hb := metric_le F (pr z)
  have h1 : 1 ≤ metric F := by linarith [explicit_gain hn h,show 0 ≤ π^2/(N:ℝ)^2 by positivity]
  rw [ratio,Real.exp_neg]
  exact ⟨(mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa),
    inv_le_one_of_one_le₀ (h1.trans hb)⟩

def filledArea (hn : 7 ≤ N) (h : Uniformized N F) : Area μ := by
  have hc : Continuous (ratio F) := ((continuous_const.mul (h.continuous.comp pr_cont)).neg).rexp
  have hi : Integrable (ratio F) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hc.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_pos (show 0 < ratio F z from Real.exp_pos _)]
      exact (ratio_bound hn h z).2
  exact ⟨ratio F,fun _ => Real.exp_pos _,hi,positive_area μ (fun _ => Real.exp_pos _) hi⟩

def cuspGap (N : ℕ) := gap (cuspArea μ) coords (tests N)
def filledGap (hn : 7 ≤ N) (h : Uniformized N F) := gap (filledArea μ hn h) coords (filledTests N)
def hasTest (hn : 7 ≤ N) (h : Uniformized N F) :=
  (quotients (filledArea μ hn h) coords (filledTests N)).Nonempty

theorem compare (hn : 7 ≤ N) (h : Uniformized N F) (ht : hasTest μ hn h) :
    metric F * cuspGap μ N ≤ filledGap μ hn h := by
  have hm : 0 < metric F :=
    lt_trans (by positivity) (explicit_gain hn h)
  refine compare_infima hm (fun z => (ratio_bound hn h z).1) ht
    (fun _ hu c => shifted hu.1 c) ?_
  intro u hu
  obtain ⟨hc,hb⟩ := regularity (by omega : 0 < N) hu
  exact ⟨hc.aestronglyMeasurable,hb⟩

end Surface
end Fill

