import SquareSumShell

/-! An elementary upper bound for the unrestricted square lattice series. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface.Rankin

open Finset UpperHalfPlane Rows

namespace SquareShell

lemma fourth_tail (n : ℕ) (hn : 0 < n) :
    (n:ℝ) * fourth n ≤ 1 / (2*(n:ℝ)^2) - 1 / (2*(↑(n+1):ℝ)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [fourth,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]

/-- Compute the first six terms exactly and bound the tail by telescoping. -/
lemma weighted_bound {n : ℕ} (hn : 6 ≤ n) :
    (∑ j ∈ range n, (j:ℝ) * fourth j) + 1 / (2*(n:ℝ)^2) < 1/8 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [sum_range_succ,fourth]
  | succ n hn ih =>
    rw [sum_range_succ]
    linarith [fourth_tail n (by omega)]

lemma fourth_sum (n : ℕ) : ∑ j ∈ range n, fourth j ≤ zeta 4 := by
  rw [← hasSum_fourth.tsum_eq]
  exact hasSum_fourth.summable.sum_le_tsum _ (fun _ _ => by unfold fourth; positivity)

lemma sum_bound {n : ℕ} (hn : 6 ≤ n) :
    ∑ j ∈ range n, (5 + 8*(j:ℝ)) * fourth j ≤ 5 * zeta 4 + 1 := by
  simp_rw [add_mul,mul_assoc]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [fourth_sum n,weighted_bound hn,show 0 ≤ 1 / (2*(n:ℝ)^2) by positivity]

end SquareShell

open SquareShell

theorem square_upper_add : epstein I ≤ 5 * zeta 4 + 1 := by
  apply (unrestricted I).summable.tsum_le_of_sum_le
  intro s
  obtain ⟨n,hn,hb⟩ := box_contains s
  exact (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => by unfold kernel; positivity)).trans
    ((box_bound n).trans (sum_bound hn))

/-- The square lattice has Epstein sum at most six times ζ(4). -/
theorem square_upper : epstein UpperHalfPlane.I ≤ 6 * zeta 4 := by
  have hz : 1 ≤ zeta 4 := by simpa [fourth] using fourth_sum 1
  linarith [square_upper_add]

end Fill.Surface.Rankin
