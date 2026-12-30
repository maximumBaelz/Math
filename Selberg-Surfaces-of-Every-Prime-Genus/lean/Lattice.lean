import Profile
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

theorem telescope {f w : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n) (hw : ∀ n, 0 ≤ w n)
    (hle : ∀ n, f n ≤ w n - w (n+1)) :
    Summable f ∧ ∑' n, f n ≤ w 0 := by
  have hfin (k : ℕ) : ∑ n ∈ Finset.range k, f n ≤ w 0 := by
    refine (Finset.sum_le_sum (fun n _ => hle n)).trans ?_
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (hw _)
  have hs := summable_of_sum_range_le hp hfin
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)⟩

theorem majorant {u v B : ℝ} (hu : 0 ≤ u) (hv : u^2 ≤ v^2) (hb : 1/2 ≤ B) :
    1/(v^2+B^2)^2 ≤ 12/B^2 * (1/(u+B) - 1/(u+B+1)) := by
  have hp : 0 < B := by linarith
  have he : (u+B)^2 ≤ 2*(v^2+B^2) := by nlinarith [sq_nonneg (u-B)]
  have h1 : (u+B)^4 ≤ 4*(v^2+B^2)^2 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) he 2]
  have h2 : B^2 * ((u+B)*(u+B+1)) ≤ (u+B)^2 * (3*(u+B)^2) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · gcongr; linarith
    · nlinarith [mul_nonneg (show 0 ≤ u+B by positivity) (show 0 ≤ 2*(u+B)-1 by linarith)]
  rw [show 1/(u+B) - 1/(u+B+1) = 1/((u+B)*(u+B+1)) by field_simp; ring]
  field_simp
  linarith

/-- Bottom row (n+1,d) of a primitive representative. -/
def weight (x y : ℝ) (n : ℕ) (d : ℤ) : ℝ :=
  if Nat.Coprime (n+1) d.natAbs then
    y^2 / (((n+1:ℝ)*x+d)^2 + ((n+1:ℝ)*y)^2)^2 else 0

def pair (x y : ℝ) (n m : ℕ) : ℝ :=
  let l := ⌊(n+1:ℝ)*x⌋
  weight x y n ((m:ℤ)-l) + weight x y n (-(m:ℤ)-1-l)

theorem weight_nonneg (x y : ℝ) (n : ℕ) (d : ℤ) : 0 ≤ weight x y n d := by
  unfold weight
  split <;> positivity

theorem row (x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) (n : ℕ) :
    Summable (pair x y n) ∧ (∑' m, pair x y n m) ≤ 24/((n+1:ℝ)^3*y) := by
  let B := (n+1:ℝ)*y
  have hy0 : 0 < y := by linarith
  have hb : 1/2 ≤ B := by unfold B; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb0 : 0 < B := by linarith
  let w (m : ℕ) := y^2*(12/B^2)*(1/((m:ℝ)+B))
  have hw (m : ℕ) : 0 ≤ w m := by unfold w; positivity
  have hs (m : ℕ) (d : ℤ) (hd : (m:ℝ)^2 ≤ ((n+1:ℝ)*x+d)^2) :
      weight x y n d ≤ w m - w (m+1) := by
    have h := mul_le_mul_of_nonneg_left (majorant (Nat.cast_nonneg m) hd hb) (sq_nonneg y)
    unfold w
    rw [Nat.cast_add, Nat.cast_one, show (m:ℝ)+1+B=m+B+1 by ring]
    unfold weight
    split
    · change y^2 / (((n+1:ℝ)*x+d)^2 + B^2)^2 ≤ _
      rw [← mul_one_div]
      linarith
    · have hx := le_trans (by positivity) h
      linarith
  have hpair (m : ℕ) : pair x y n m ≤ 2*w m - 2*w (m+1) := by
    unfold pair
    dsimp only
    rw [show 2*w m-2*w (m+1) = (w m-w (m+1))+(w m-w (m+1)) by ring]
    apply add_le_add
    · apply hs
      push_cast
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
      linarith [Int.floor_le ((n+1:ℝ)*x)]
    · apply hs
      push_cast
      rw [← neg_sq ((n+1:ℝ)*x+_)]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
      linarith [Int.lt_floor_add_one ((n+1:ℝ)*x)]
  have H := telescope (f := pair x y n) (w := fun m => 2*w m)
    (fun _ => add_nonneg (weight_nonneg ..) (weight_nonneg ..))
    (fun m => mul_nonneg (by norm_num) (hw m)) hpair
  refine ⟨H.1, H.2.trans (le_of_eq ?_)⟩
  unfold w B
  rw [Nat.cast_zero, zero_add]
  field_simp
  ring

def eisenstein (x y : ℝ) := y^2 + ∑' n, ∑' m, pair x y n m

theorem lattice_bound (x : ℝ) {y : ℝ} (hy : 1/2 ≤ y) :
    Summable (fun n => ∑' m, pair x y n m) ∧
      (eisenstein x y - y^2)*y ≤ 48 := by
  have hy0 : 0 < y := by linarith
  let w (n : ℕ) := 48/((n+1:ℝ)*y)
  have hrow (n : ℕ) : (∑' m, pair x y n m) ≤ w n - w (n+1) := by
    apply (row x hy n).2.trans
    unfold w
    push_cast
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have H := telescope (f := fun n => ∑' m, pair x y n m) (w := w)
    (fun _ => tsum_nonneg fun _ => add_nonneg (weight_nonneg ..) (weight_nonneg ..))
    (by intro n; unfold w; positivity) hrow
  refine ⟨H.1, ?_⟩
  have ht : (∑' n, ∑' m, pair x y n m) ≤ 48/y := by simpa [w] using H.2
  unfold eisenstein
  rw [add_sub_cancel_left]
  exact (le_div_iff₀ hy0).mp ht

def K : ℝ := 1 + 48*(2*π)^3

theorem K_ge : 1 ≤ K := by unfold K; exact le_add_of_nonneg_right (by positivity)

theorem scaled_bound (x : ℝ) {y a t : ℝ} (hy : 1/2 ≤ y)
    (ha : 0 < a) (ht : t^2 = (2*π*a)^2 * eisenstein x y) :
    (t^2-(2*π*a*y)^2)*(2*π*a*y) ≤ K*a^3 := by
  rw [ht]
  have h := mul_le_mul_of_nonneg_left (lattice_bound x hy).2
    (show 0 ≤ (2*π*a)^3 by positivity)
  unfold K
  linarith [show 0 < a^3 by positivity]

end Fill

