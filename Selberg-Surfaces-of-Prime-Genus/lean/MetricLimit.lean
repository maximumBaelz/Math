import PrincipalResults
import Mathlib.Analysis.Asymptotics.Lemmas
set_option autoImplicit false
noncomputable section
open Real Filter Topology Asymptotics UpperHalfPlane
namespace Fill.Surface

variable (M : ∀ n : ℕ, 7 ≤ n → ModularCover n)

/-- Use actual metric densities above level six. Changing finitely many
entries leaves both the normalized limit and its uniqueness unchanged. -/
def comparisonSequence (n : ℕ) :=
  if h : 7 ≤ n then
    let _ : NeZero n := ⟨by omega⟩
    ⨅ z : ℍ, (M n h).squaredRatio z
  else (1:ℝ)

theorem sequence_eventually :
    ∀ᶠ n in atTop, comparisonSequence M n = metric (familyRatio M n) := by
  filter_upwards [eventually_ge_atTop 7] with n hn
  let : NeZero n := ⟨by omega⟩
  simpa only [comparisonSequence, familyRatio,hn,↓reduceDIte] using (M n hn).comparison_factor

theorem normalized_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (comparisonSequence M n - 1))
      atTop (𝓝 (45*L₃)) := by
  have h0 : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^2) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using h.pow 2
  have hO : (fun n : ℕ => (n:ℝ)^2 * (comparisonSequence M n - 1) - 45*L₃)
      =O[atTop] (fun n : ℕ => ((n:ℝ)⁻¹)^2) := by
    obtain ⟨c,hc⟩ := (family_sharp M).bound
    apply IsBigO.of_bound c
    filter_upwards [sequence_eventually M, hc, eventually_ge_atTop 7] with n hn hb hn'
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hl : (n:ℝ)^2 * (comparisonSequence M n - 1) - 45*L₃ =
        (n:ℝ)^2 * (metric (familyRatio M n) - (1+45*L₃/(n:ℝ)^2)) := by
      rw [hn]
      field_simp
      ring
    rw [hl,norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)⁻¹)^4),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_eq (by field_simp)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_zero] using (hO.trans_tendsto h0).norm

theorem unique_coefficient {c : ℝ} (hc :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (comparisonSequence M n - 1)) atTop (𝓝 c)) :
    c = 45 * L₃ :=
  tendsto_nhds_unique hc (normalized_limit M)

end Fill.Surface

