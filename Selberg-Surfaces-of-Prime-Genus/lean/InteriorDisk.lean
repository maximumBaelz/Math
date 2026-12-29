import InteriorMaximum

/-! A Cartesian-product maximum principle gives a one-point Lipschitz
estimate on a closed disk from bounds on a function and its Laplacian. -/
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology Metric InnerProductSpace
open scoped ContDiff Laplacian
namespace Fill.Lift.Slash.Interior

open Complex (I)

def disk : Set ℂ := closedBall I (1/2)

lemma disk_compact : IsCompact disk := isCompact_closedBall _ _

lemma center_mem : I ∈ disk := mem_closedBall_self (by norm_num)

lemma disk_nhds : disk ∈ 𝓝 I := closedBall_mem_nhds _ (by norm_num)

lemma height {z : ℂ} (hz : z ∈ disk) : 1/2 ≤ z.im := by
  have hd : ‖z-I‖ ≤ 1/2 := by simpa [disk, dist_eq_norm] using hz
  have h := (abs_le.mp ((Complex.abs_im_le_norm _).trans hd)).1
  rw [Complex.sub_im, Complex.I_im] at h
  linarith

variable {f : ℂ → ℝ} {D B L : ℝ} {a b : ℂ}

private lemma score_continuous (hf : ContinuousOn f disk) (D C : ℝ) :
    ContinuousOn (score f D C) (disk ×ˢ disk) := by
  have h₁ : ContinuousOn (fun p : ℂ × ℂ => f p.1) (disk ×ˢ disk) :=
    hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have h₂ : ContinuousOn (fun p : ℂ × ℂ => f p.2) (disk ×ˢ disk) :=
    hf.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have h₃ : Continuous (fun p : ℂ × ℂ => penalty D C p.1 p.2) := by
    unfold penalty
    fun_prop
  exact (h₁.sub h₂).sub h₃.continuousOn

/-- Positive values cannot occur on the boundary or the diagonal. -/
private lemma positive_interior (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ x ∈ disk, |f x| ≤ B) (ha : a ∈ disk) (hc : b ∈ disk)
    (hs : 0 < score f D (8*B) (a,b)) :
    0 < B ∧ a ≠ b ∧ disk ×ˢ disk ∈ 𝓝 (a,b) := by
  have hd : ‖a-b‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right a b I).trans (by
      linarith [mem_closedBall.mp ha, mem_closedBall.mp hc])
  have hd' : 0 ≤ D * (‖a-b‖ - ‖a-b‖^2) :=
    mul_nonneg hD (by nlinarith [norm_nonneg (a-b)])
  have hx := (abs_le.mp (hb a ha)).2
  have hy := (abs_le.mp (hb b hc)).1
  change 0 < f a - f b -
    (D * (‖a-b‖ - ‖a-b‖^2) + 8*B * (‖a-I‖^2 + ‖b-I‖^2)) at hs
  have hh : 8*B * (‖a-I‖^2 + ‖b-I‖^2) < 2*B := by linarith
  have hp : 0 < B := by
    have h : 0 ≤ 8*B * (‖a-I‖^2 + ‖b-I‖^2) := by positivity
    linarith
  have hsq : ‖a-I‖^2 + ‖b-I‖^2 < 1/4 := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 8*B)).mp
    linarith
  refine ⟨hp, ?_, prod_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall)
    (mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall)⟩
  · intro e
    subst b
    simp only [sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_add] at hs
    have h : 0 ≤ 8*B * (‖a-I‖^2 + ‖a-I‖^2) := by positivity
    linarith
  · rw [mem_ball, dist_eq_norm]
    nlinarith [sq_nonneg ‖b-I‖]
  · rw [mem_ball, dist_eq_norm]
    nlinarith [sq_nonneg ‖a-I‖]

theorem score_nonpos (hB : 0 ≤ B) (hL : 0 ≤ L) (hf : ∀ x ∈ disk, ContDiffAt ℝ 2 f x)
    (hb : ∀ x ∈ disk, |f x| ≤ B) (hl : ∀ x ∈ disk, |(Δ f) x| ≤ L)
    {p : ℂ × ℂ} (hp : p ∈ disk ×ˢ disk) : score f (9*B + L) (8*B) p ≤ 0 := by
  have hc : ContinuousOn f disk := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨⟨a,b⟩, h, hm⟩ := (disk_compact.prod disk_compact).exists_isMaxOn ⟨p,hp⟩
    (score_continuous hc (9*B + L) (8*B))
  apply (hm hp).trans
  by_contra! hs
  obtain ⟨hpos,hne,hi⟩ := positive_interior hB (by positivity) hb h.1 h.2 hs
  have he := max_laplacian (hf a h.1) (hf b h.2) (hm.isLocalMax hi) hne
  linarith [(abs_le.mp (hl a h.1)).1, (abs_le.mp (hl b h.2)).2]

theorem real_bound (hB : 0 ≤ B) (hL : 0 ≤ L) (hf : ∀ x ∈ disk, ContDiffAt ℝ 2 f x)
    (hb : ∀ x ∈ disk, |f x| ≤ B) (hl : ∀ x ∈ disk, |(Δ f) x| ≤ L)
    {x : ℂ} (hx : x ∈ disk) : f x - f I ≤ (9*B + L) * ‖x-I‖ := by
  have h := score_nonpos hB hL hf hb hl (p := (x,I)) ⟨hx,center_mem⟩
  simp only [score, penalty, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] at h
  linarith [mul_nonneg (add_nonneg hB hL) (sq_nonneg ‖x-I‖)]

/-- Project the complex difference onto a norming real functional.
The same bound on the Laplacian applies to every projection. -/
theorem derivative_bound {u : ℂ → ℂ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hu : ∀ x ∈ disk, ContDiffAt ℝ 2 u x)
    (hb : ∀ x ∈ disk, ‖u x‖ ≤ B) (hl : ∀ x ∈ disk, ‖(Δ u) x‖ ≤ L) :
    ‖fderiv ℝ u I‖ ≤ 9*B + L := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [disk_nhds] with x hx
  obtain ⟨ℓ,hℓ,he⟩ := exists_dual_vector'' ℝ (u x - u I)
  have he' : ℓ (u x - u I) = ‖u x - u I‖ := he
  rw [← he', map_sub]
  have hb' (y : ℂ) (hy : y ∈ disk) : |ℓ (u y)| ≤ B := by
    rw [← Real.norm_eq_abs]
    simpa only [one_mul] using ℓ.le_of_opNorm_le_of_le hℓ (hb y hy)
  have hl' (y : ℂ) (hy : y ∈ disk) : |(Δ (ℓ ∘ u)) y| ≤ L := by
    rw [(hu y hy).laplacian_CLM_comp_left, Function.comp_apply, ← Real.norm_eq_abs]
    simpa only [one_mul] using ℓ.le_of_opNorm_le_of_le hℓ (hl y hy)
  exact real_bound hB hL (f := ℓ ∘ u)
    (fun y hy => ℓ.contDiff.contDiffAt.comp y (hu y hy)) hb' hl' hx

end Fill.Lift.Slash.Interior
