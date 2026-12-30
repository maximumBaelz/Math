import SquarePairBase

/-! The two coordinate axes compensate for the loss in the quarter-turn
estimate on all other rows. The primitive sum has only four axis rows. -/

set_option autoImplicit false
noncomputable section
open Real UpperHalfPlane
namespace Fill.Surface.Rankin

open Rows

namespace SquarePair

private lemma edge {t : ℝ} (ht : 0 ≤ t) :
    3 ≤ ((t+1)^2 + (t+1)^2 / (t^2 + (t+1)^2)^2) +
      (2*(t+1) / (1 + (t^2 + (t+1)^2)))^2 := by
  have h : 0 ≤ t^3 * (16*t^7 + 96*t^6 + 240*t^5 + 368*t^4 + 360*t^3 +
      240*t^2 + 100*t + 24) := by positivity
  field_simp
  linear_combination h

lemma axis_bound {z : ℍ} (hy : 1 ≤ z.im) (hx : |z.re| ≤ z.im - 1) :
    3 - retention z ≤ z.im^2 + z.im^2 / (z.re^2 + z.im^2)^2 := by
  have h := edge (sub_nonneg.mpr hy)
  rw [sub_add_cancel] at h
  have he : z.re^2 ≤ (z.im - 1)^2 := by
    rw [← sq_abs z.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hp := z.im_pos
  rw [sub_le_iff_le_add, retention]
  exact h.trans (by gcongr)

def axis : Finset Row := {(0,1), (0,-1), (1,0), (-1,0)}

lemma axis_value {v : Row} (hv : v ∈ axis) (z : ℍ) :
    total z v + total z (rotate v) = z.im^2 + z.im^2 / (z.re^2 + z.im^2)^2 := by
  simp only [axis, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp [total, rotate, Int.isCoprime_iff_gcd_eq_one, Complex.normSq_apply, pow_two] <;> ring

lemma axis_unit {v : Row} (hv : v ∈ axis) : total UpperHalfPlane.I v = 1 := by
  simp only [axis, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    simp [total, Int.isCoprime_iff_gcd_eq_one, Complex.normSq_apply]

lemma total_sum (z : ℍ) : HasSum (total z) (2 * E z) := by
  have hs : Summable (total z) := by
    refine (unrestricted z).summable.of_nonneg_of_le ?_ ?_
    · intro v
      unfold total
      split <;> positivity
    · intro v
      unfold total kernel
      split
      · exact le_rfl
      · positivity
  rw [E, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact hs.hasSum

lemma axis_sum (q : ℝ) :
    HasSum (fun v => if v ∈ axis then 3*(1-q) else 0) (12*(1-q)) := by
  let g := fun v => if v ∈ axis then 3*(1-q) else 0
  have hg : ∀ v ∉ axis, g v = 0 := fun v hv => ite_eq_right hv
  have h : HasSum g (∑ v ∈ axis, g v) := hasSum_sum_of_ne_finset_zero hg
  have he : (∑ v ∈ axis, g v) = 12*(1-q) := by
    have hcard : axis.card = 4 := by decide
    rw [Finset.sum_congr rfl (g := fun _ => 3*(1-q)) (fun v hv => ite_eq_left hv),
      Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
    ring
  rwa [he] at h

/-- The pointwise lower bound is sharpened on the four primitive axis rows. -/
lemma comparison {z : ℍ} (hy : 1 ≤ z.im) (hx : |z.re| ≤ z.im - 1) :
    2 * retention z * (2 * E UpperHalfPlane.I) + 12*(1-retention z) ≤ 2*E z + 2*E z := by
  have hz := total_sum z
  have hr := rotate.hasSum_iff.mpr hz
  apply hasSum_le _ (((total_sum UpperHalfPlane.I).mul_left (2 * retention z)).add
    (axis_sum (retention z))) (hz.add hr)
  intro v
  change 2 * retention z * total UpperHalfPlane.I v +
    (if v ∈ axis then 3*(1-retention z) else 0) ≤ total z v + total z (rotate v)
  by_cases hv : v ∈ axis
  · rw [ite_eq_left hv, axis_unit hv, axis_value hv]
    linarith [axis_bound hy hx]
  · rw [ite_eq_right hv, add_zero]
    exact total_pair z v

end SquarePair

/-- Comparison with the square lattice in the cone above i. -/
theorem square_far {z : ℍ} (hy : 1 ≤ z.im) (hx : |z.re| ≤ z.im - 1)
    (hu : epstein UpperHalfPlane.I ≤ 6 * zeta 4) :
    epstein UpperHalfPlane.I ≤ epstein z := by
  have hp : 0 < 2 * zeta 4 := by rw [zeta_four]; positivity
  rw [epstein_eq] at hu
  have hi : E UpperHalfPlane.I ≤ 3 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith
  rw [epstein_eq, epstein_eq]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have h := mul_nonneg (sub_nonneg.mpr (SquarePair.retention_le_one z)) (sub_nonneg.mpr hi)
  linarith [SquarePair.comparison hy hx]

end Fill.Surface.Rankin
