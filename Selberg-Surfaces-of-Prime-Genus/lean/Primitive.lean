import MetricBounds
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

namespace Rows

abbrev I := Unit ⊕ (ℕ × ℤ)
def term (x y : ℝ) : I → ℝ := Sum.elim (fun _ => y^2) (fun i => weight x y i.1 i.2)
def series (x y : ℝ) := ∑' i, term x y i

theorem signed_row (x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) (n : ℕ) :
    HasSum (weight x y n) (∑' m, pair x y n m) := by
  let l := ⌊(n+1:ℝ)*x⌋
  let a (m : ℕ) := weight x y n ((m:ℤ)-l)
  let b (m : ℕ) := weight x y n (-(m:ℤ)-1-l)
  have ha : Summable a := (row x hy n).1.of_nonneg_of_le (fun _ => weight_nonneg ..)
    (fun m => le_add_of_nonneg_right (weight_nonneg ..))
  have hb : Summable b := (row x hy n).1.of_nonneg_of_le (fun _ => weight_nonneg ..)
    (fun m => le_add_of_nonneg_left (weight_nonneg ..))
  have h : (∑' m, pair x y n m) = (∑' m, a m) + ∑' m, b m := ha.tsum_add hb
  rw [h, ← (Equiv.subRight l).hasSum_iff]
  refine HasSum.of_nat_of_neg_add_one ha.hasSum ?_
  convert hb.hasSum using 1
  funext m
  change weight x y n (-((m:ℤ)+1)-l) = weight x y n (-(m:ℤ)-1-l)
  ring_nf

theorem sum_all (x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) :
    HasSum (term x y) (eisenstein x y) := by
  let w (i : ℕ × ℤ) := weight x y i.1 i.2
  have e (n : ℕ) : (∑' d, w (n,d)) = ∑' m, pair x y n m := (signed_row x hy n).tsum_eq
  have hs : Summable w := by
    refine (summable_prod_of_nonneg (f := w) (fun _ => weight_nonneg ..)).mpr
      ⟨fun n => (signed_row x hy n).summable,?_⟩
    simp_rw [e]
    exact (lattice_bound x hy).1
  unfold eisenstein
  apply HasSum.sum
  · simp [term]
  · have hx := hs.hasSum
    rw [hs.tsum_prod] at hx
    simp_rw [e] at hx
    exact hx

theorem series_eq (x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) :
    series x y = eisenstein x y := (sum_all x hy).tsum_eq

theorem majorizes (x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) : y^2 ≤ series x y := by
  apply (sum_all x hy).summable.le_tsum (Sum.inl ())
  rintro (i|i) _
  · exact sq_nonneg _
  · exact weight_nonneg ..

end Rows
end Fill

