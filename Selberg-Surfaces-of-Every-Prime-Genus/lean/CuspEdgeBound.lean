import CuspEdgeGradient
import CuspEdgeMoments

/-! A spectral gap above one quarter would uniformly bound the second
moments of all the subcritical test functions. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology UpperHalfPlane
namespace Fill.Surface.Edge
open Q

variable {N : ℕ} [NeZero N] {s : ℝ}

theorem second_moment (N : ℕ) [NeZero N] (hs : 0 ≤ s) (ht : s < 1/2) :
    Integrable (fun z => trial s z ^ 2) (area N) := by
  simp_rw [square]
  exact (integrable_iff N (by positivity : 0 ≤ s*2)).mpr (by linarith)

/-- Subtracting the average gives a permissible test whenever its variance
is positive. For zero variance the inequality holds by nonnegative energy. -/
private theorem poincare {u : ℍ → ℝ} (hu : u ∈ tests N)
    (h₁ : Integrable u (area N)) (h₂ : Integrable (fun z => u z ^ 2) (area N))
    (hd : Integrable (grad coords u) (area N)) :
    cuspGap (area N) N * ((∫ z, u z ^ 2 ∂area N) -
      (∫ z, u z ∂area N) ^ 2 / (∫ _ : ℍ, (1:ℝ) ∂area N)) ≤
        ∫ z, grad coords u z ∂area N := by
  let d := cuspArea (area N)
  let c := mean d u
  let v := translate u c
  have he : (fun z => d.w z * (v z)^2) = fun z => u z^2 - 2*c*u z + c^2 := by
    funext z
    change 1 * (u z - c)^2 = _
    ring
  have hd₀ : 0 < ∫ _ : ℍ, (1:ℝ) ∂area N := d.mass
  have hsub : Integrable (fun z => u z^2 - 2*c*u z) (area N) :=
    h₂.sub (h₁.const_mul _)
  have hm : mass2 d v = (∫ z, u z ^ 2 ∂area N) -
      (∫ z, u z ∂area N) ^ 2 / (∫ _ : ℍ, (1:ℝ) ∂area N) := by
    rw [mass2, he, integral_add hsub (integrable_const _),
      integral_sub h₂ (h₁.const_mul _), integral_const_mul]
    have hconst : (∫ _ : ℍ, c^2 ∂area N) = (∫ _ : ℍ, (1:ℝ) ∂area N) * c^2 := by
      rw [← integral_mul_const]
      simp only [one_mul]
    rw [hconst]
    have hc : c = (∫ z, u z ∂area N) / (∫ _ : ℍ, (1:ℝ) ∂area N) := by
      simp only [c, mean, d, cuspArea, one_mul]
    rw [hc]
    field_simp
    ring
  rw [← hm]
  by_cases hv : 0 < mass2 d v
  · obtain ⟨hx,hy,_⟩ := frame_data hu
    have ht : Test d coords (tests N) v := by
      refine ⟨shifted hu c, fun z => (hx z).sub_const c, fun z => (hy z).sub_const c,
        ?_, ?_, ?_, recentre d u ?_, hv⟩
      · rw [show grad coords v = grad coords u from unchanged _ _ _]
        exact hd
      · simp only [d, cuspArea, one_mul]
        exact h₁.sub (integrable_const _)
      · rw [he]
        exact hsub.add (integrable_const _)
      · simpa only [d, cuspArea, one_mul] using h₁
    have hb := by_definition ht
    rw [conformal, show grad coords v = grad coords u from unchanged _ _ _] at hb
    exact hb
  · have hg : 0 ≤ cuspGap (area N) N := Real.sInf_nonneg quotients_nn
    exact (mul_nonpos_of_nonneg_of_nonpos hg (le_of_not_gt hv)).trans
      (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem subcritical (N : ℕ) [NeZero N] (hs : 0 ≤ s) (ht : s < 1/2) :
    cuspGap (area N) N * ((∫ z, trial s z ^ 2 ∂area N) -
      (∫ z, trial s z ∂area N) ^ 2 / (∫ _ : ℍ, (1:ℝ) ∂area N)) ≤
        1/4 * ∫ z, trial s z ^ 2 ∂area N := by
  have h₁ := (integrable_iff N hs).mpr (by linarith : s < 1)
  have h₂ := second_moment N hs ht
  have th := trial_test s N
  have hd : Integrable (grad coords (trial s)) (area N) := by
    apply (h₂.const_mul (1/4 : ℝ)).mono' (frame_data th).2.2.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (show 0 ≤ grad coords (trial s) z from
        add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact grad_bound hs ht.le z
  apply (poincare th h₁ h₂ hd).trans
  rw [← integral_const_mul]
  exact integral_mono hd (h₂.const_mul _) (grad_bound hs ht.le)

/-- A uniform bound derived solely from the integrability of the first
moment at the endpoint and a hypothetical strict spectral gap. -/
theorem uniform_bound (hg : 1/4 < cuspGap (area N) N) :
    ∃ B : ℝ, ∀ s : ℝ, 0 ≤ s → s < 1/2 → (∫ z, trial s z ^ 2 ∂area N) ≤ B := by
  let L := cuspGap (area N) N
  let m := ∫ _ : ℍ, (1:ℝ) ∂area N
  let A := ∫ z, trial (1/2) z ∂area N
  have hm : 0 < m := (cuspArea (area N)).mass
  have hl : 1/4 < L := hg
  refine ⟨L * (A^2 / m) / (L-1/4), fun s hs ht => ?_⟩
  have hi : (∫ z, trial s z ∂area N) ≤ A := by
    refine integral_mono ((integrable_iff N hs).mpr (by linarith))
      ((integrable_iff N (by norm_num : (0 : ℝ) ≤ 1/2)).mpr (by norm_num)) ?_
    intro z
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [H_base z] : 1 ≤ H z) ht.le
  have hn : 0 ≤ ∫ z, trial s z ∂area N := integral_nonneg fun z => (trial_pos _ z).le
  have hb := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hi 2) hm.le) (by linarith : 0 ≤ L)
  have h := subcritical N hs ht
  change L * ((∫ z, trial s z ^ 2 ∂area N) - (∫ z, trial s z ∂area N) ^ 2 / m) ≤ _ at h
  rw [le_div_iff₀ (sub_pos.mpr hl)]
  linarith

end Fill.Surface.Edge
