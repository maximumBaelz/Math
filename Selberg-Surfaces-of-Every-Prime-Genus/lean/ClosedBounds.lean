import LocalHecke
import AtlasFilling
import GenusGrowth
import CuspsIndex
import Rellich

/-! 
# The compactified principal family
The quantitative estimate, the spectral inference, and the identification
of a Rayleigh infimum with an attained eigenvalue have separate dependencies.
-/
set_option autoImplicit false
noncomputable section
open Real Filter Topology Asymptotics
namespace Fill.Surface
open Q

variable {N : ℕ} [NeZero N] {F : X → ℝ}

theorem metric_comparison (hn : 7 ≤ N) (h : Uniformized N F) :
    metric F * cuspGap (area N) N ≤ filledGap (area N) hn h ∧
    factor N L₃ ≤ metric F ∧ 1 + 45*L₃/(N:ℝ)^2 < factor N L₃ := by
  obtain ⟨h₁,h₂,h₃,_⟩ := quantitative_B_exact hn h
  exact ⟨h₁,h₂,h₃⟩

theorem factor_gt_one (hn : 7 ≤ N) (h : Uniformized N F) : 1 < factor N L₃ := by
  have hp := L₃_series.2
  have hn' : 0 < N := by omega
  exact lt_trans (lt_add_of_pos_right _ (by positivity)) (metric_comparison hn h).2.2

/-- A weak Selberg bound on the filled surface follows from this relaxed,
level-dependent cuspidal-surface bound, even without S or Plancherel. -/
theorem from_relaxed (hn : 7 ≤ N) (h : Uniformized N F)
    (ht : (1/4)/factor N L₃ ≤ cuspGap (area N) N) :
    1/4 ≤ filledGap (area N) hn h := by
  have hf : 0 < factor N L₃ := zero_lt_one.trans (factor_gt_one hn h)
  obtain ⟨h₁,h₂,_⟩ := metric_comparison hn h
  have h0 : 0 ≤ cuspGap (area N) N :=
    le_trans (div_nonneg (by norm_num) hf.le) ht
  exact ((div_le_iff₀' hf).mp ht).trans
    ((mul_le_mul_of_nonneg_right h₂ h0).trans h₁)

theorem B_spectral (hn : 7 ≤ N) (h : Uniformized N F)
    (s : Interface.FirstClause) (pl : Plancherel N) :
    cuspGap (area N) N = 1/4 ∧
    1/4 + 45*L₃/(4*(N:ℝ)^2) < filledGap (area N) hn h ∧
    ∀ μ ∈ positiveValues N F, 1/4 + 45*L₃/(4*(N:ℝ)^2) < μ := by
  have hg := cusp_exact N s pl
  exact ⟨hg,(quantitative_B_exact hn h).2.2.2 hg.ge,
    fun _ he => positive_strict hn h he hg.ge⟩

theorem B_first (hn : 7 ≤ N) (h : Uniformized N F)
    (s : Interface.FirstClause) (pl : Plancherel N) (spec : CompactResolution hn h) :
    ∃ μ, IsLeast (positiveValues N F) μ ∧ metric F * cuspGap (area N) N ≤ μ ∧
      1/4 + 45*L₃/(4*(N:ℝ)^2) < μ :=
  ⟨_,least_eigenvalue spec,(metric_comparison hn h).1,(B_spectral hn h s pl).2.1⟩

omit [NeZero N] in
theorem B_at_101 {g : ℕ} (h : Uniformized 101 F)
    (gb : (quotientArea 101).real Set.univ =
      2 * π * (2 * (g : ℝ) - 2 + Nat.card (PrincipalCusps 101)))
    (s : Interface.FirstClause) (pl : Plancherel 101) :
    g = 40376 ∧ (0.25086:ℝ) < filledGap (area 101) (by decide : 7 ≤ 101) h :=
  ⟨genus_101_of_gaussBonnet gb, filledGap_101 h (cusp_exact 101 s pl).ge⟩

end Fill.Surface

