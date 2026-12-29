import CuspEdgeBound

/-! The cusp test functions approach the bottom of the continuous spectrum.
The argument needs neither spectral decomposition nor uniformization. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology UpperHalfPlane
open scoped ENNReal
namespace Fill.Surface

namespace Edge

/-- A uniform bound on the second moments passes to the endpoint by Fatou's
lemma. There the square of the limiting function is precisely the height. -/
theorem endpoint_integrable {N : ℕ} [NeZero N] {B : ℝ}
    (hb : ∀ s : ℝ, 0 ≤ s → s < 1/2 → (∫ z, trial s z ^ 2 ∂area N) ≤ B) :
    Integrable (trial 1) (area N) := by
  let l := 𝓝[<] (1/2 : ℝ)
  have ht (z : ℍ) : Tendsto (fun s : ℝ => trial s z ^ 2) l (𝓝 (trial 1 z)) := by
    have hs : Tendsto (fun s : ℝ => s) l (𝓝 (1/2 : ℝ)) := nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := H z)).rpow hs (Or.inl (H_pos z).ne')
    have he : trial (1/2) z ^ 2 = trial 1 z := by rw [square]; norm_num
    rw [← he]
    exact h.pow 2
  have hu : ∀ᶠ s : ℝ in l, 0 ≤ s ∧ s < 1/2 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (le_mem_nhds (by norm_num : (0 : ℝ) < 1/2))).and self_mem_nhdsWithin
  refine ⟨(trial_cont _).aestronglyMeasurable, ?_⟩
  calc
    (∫⁻ z, ‖trial 1 z‖ₑ ∂area N) =
        ∫⁻ z, liminf (fun s : ℝ => ‖trial s z ^ 2‖ₑ) l ∂area N :=
      lintegral_congr fun z => (ht z).enorm.liminf_eq.symm
    _ ≤ liminf (fun s : ℝ => ∫⁻ z, ‖trial s z ^ 2‖ₑ ∂area N) l :=
      lintegral_liminf_le' (fun s => ((trial_cont s).pow 2).aemeasurable.enorm)
    _ ≤ ENNReal.ofReal B := by
      refine liminf_le_of_frequently_le' (hu.mono ?_).frequently
      intro s hs
      rw [← ofReal_integral_norm_eq_lintegral_enorm (second_moment N hs.1 hs.2)]
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hb s hs.1 hs.2)
    _ < ⊤ := ENNReal.ofReal_lt_top

end Edge

/-- At every positive principal level the smooth mean-zero Rayleigh infimum
is at most `1/4`. This is the upper bound, independent of the Maass input. -/
theorem cuspGap_upper (N : ℕ) [NeZero N] : cuspGap (area N) N ≤ 1/4 := by
  by_contra! hg
  obtain ⟨B,hB⟩ := Edge.uniform_bound hg
  have h := (Edge.integrable_iff N (by norm_num : (0:ℝ) ≤ 1)).mp
    (Edge.endpoint_integrable hB)
  exact lt_irrefl _ h

end Fill.Surface
