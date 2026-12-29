import PrincipalMetric
import SobolevGraph
import L3Digits

/-! # Quantitative cusp filling on the principal family
Use the graph norm on the smooth mean-zero core. An identification with
the least weak eigenvalue is available separately under compact spectral
resolution. No hypothesis about the value of a spectral gap is needed. -/
set_option autoImplicit false
noncomputable section
open Real Filter Topology Asymptotics UpperHalfPlane
namespace Fill.Surface
open Q

variable {N : ℕ} [NeZero N]

/-- The comparison and the strict metric estimate do not invoke S. -/
theorem theorem_B (hn : 7 ≤ N) (m : ModularCover N) :
    (⨅ z : ℍ, m.squaredRatio z) * cuspH1Gap (area N) N ≤
      filledH1Gap (area N) hn m.uniformized ∧
    factor N L₃ ≤ (⨅ z : ℍ, m.squaredRatio z) ∧
    1 + 45*L₃/(N:ℝ)^2 < factor N L₃ := by
  rw [m.comparison_factor,cuspH1Gap_eq,filledH1Gap_eq]
  exact metric_comparison hn m.uniformized

/-- The conclusion under S on each level N. -/
theorem B_under_S (hn : 7 ≤ N) (m : ModularCover N)
    (s : Interface.FirstClause) (pl : Plancherel N) :
    cuspH1Gap (area N) N = 1/4 ∧
    1/4 + 45*L₃/(4*(N:ℝ)^2) < filledH1Gap (area N) hn m.uniformized ∧
    ∀ μ ∈ positiveValues N m.F, 1/4 + 45*L₃/(4*(N:ℝ)^2) < μ := by
  rw [cuspH1Gap_eq,filledH1Gap_eq]
  exact B_spectral hn m.uniformized s pl

theorem B_least (hn : 7 ≤ N) (m : ModularCover N)
    (spec : CompactResolution hn m.uniformized) :
    IsLeast (positiveValues N m.F) (filledH1Gap (area N) hn m.uniformized) := by
  rw [filledH1Gap_eq]
  exact least_eigenvalue spec

theorem B_closed (hn : 7 ≤ N) (m : ModularCover N)
    (s : Interface.FirstClause) (pl : Plancherel N)
    (spec : CompactResolution hn m.uniformized) :
    ∃ μ, IsLeast (positiveValues N m.F) μ ∧
      (⨅ z : ℍ, m.squaredRatio z) * cuspH1Gap (area N) N ≤ μ ∧
      1/4 + 45*L₃/(4*(N:ℝ)^2) < μ :=
  ⟨_, B_least hn m spec, (theorem_B hn m).1, (B_under_S hn m s pl).2.1⟩

theorem B_example (m : ModularCover 101) {g : ℕ}
    (gb : (quotientArea 101).real Set.univ =
      2 * π * (2 * (g : ℝ) - 2 + Nat.card (PrincipalCusps 101)))
    (s : Interface.FirstClause) (pl : Plancherel 101) :
    Nat.card (Sheets 101) = 515100 ∧ Nat.card (PrincipalCusps 101) = 5100 ∧
    g = 40376 ∧ (0.25086:ℝ) < filledH1Gap (area 101) (by decide : 7 ≤ 101) m.uniformized := by
  rw [filledH1Gap_eq]
  exact ⟨sheets_101,principal_cusps_101,B_at_101 m.uniformized gb s pl⟩

/-- An independent sufficient condition, allowing exceptional levels.
Here the set quantifies exactly over the integers at least seven. -/
def relaxedLevels : Set ℕ :=
  {n | ∃ h : 7 ≤ n, let _ : NeZero n := ⟨by omega⟩; (1/4) / factor n L₃ ≤ cuspH1Gap (area n) n}

theorem infinitely_often (M : ∀ n : ℕ, 7 ≤ n → ModularCover n)
    (h : relaxedLevels.Infinite) (B : ℝ) :
    ∃ (n : ℕ) (hn : 7 ≤ n), let _ : NeZero n := ⟨by omega⟩; B < compactGenus n ∧
                            1/4 ≤ filledH1Gap (area n) hn (M n hn).uniformized := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (compactGenus_tendsto.eventually (eventually_gt_atTop B))
  obtain ⟨n,⟨hn,he⟩,hkn⟩ := h.exists_gt k
  let : NeZero n := ⟨by omega⟩
  refine ⟨n,hn,hk n hkn.le,?_⟩
  rw [filledH1Gap_eq]
  apply from_relaxed
  change (1/4)/factor n L₃ ≤ cuspH1Gap (area n) n at he
  rwa [cuspH1Gap_eq] at he

end Fill.Surface

