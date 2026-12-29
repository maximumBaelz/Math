import WeakSpectrum
import DomainMass
import Weyl
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill
open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

variable {N : ℕ} [NeZero N] {F : X → ℝ}

variable {u : ℍ → ℝ} {μ : ℝ}

theorem Weak.test (hu : Weak N F u μ) (hp : 0 < μ) (hn : 7 ≤ N)
    (h : Uniformized N F) :
    Test (filledArea (area N) hn h) coords (filledTests N) u := by
  exact (filled_test_iff (by omega) _).mpr ⟨hu.1, hu.2.1, hu.centered hp⟩

theorem positive_quotient (hn : 7 ≤ N) (h : Uniformized N F)
    (he : μ ∈ positiveValues N F) :
    μ ∈ quotients (filledArea (area N) hn h) coords (filledTests N) := by
  obtain ⟨hp,u,hu⟩ := he
  have ht := hu.test hp hn h
  exact ⟨u,ht,by rw [hu.identity hn h, mul_div_cancel_right₀ _ ht.norm.ne']⟩

/-- The lower bound for every weak eigenvalue uses no compact spectral
decomposition, spectral completeness, or attainment of an infimum. -/
theorem positive_bound (hn : 7 ≤ N) (h : Uniformized N F)
    (he : μ ∈ positiveValues N F) :
    metric F * cuspGap (area N) N ≤ μ := by
  obtain ⟨u,hu,rfl⟩ := positive_quotient hn h he
  exact each_test hn h hu

theorem positive_strict (hn : 7 ≤ N) (h : Uniformized N F)
    (he : μ ∈ positiveValues N F) (hg : 1/4 ≤ cuspGap (area N) N) :
    1/4 + 45*L₃/(4*(N:ℝ)^2) < μ :=
  ((quantitative_B_exact hn h).2.2.2 hg).trans_le
    (csInf_le ⟨0, fun r hr => quotients_nn r hr⟩ (positive_quotient hn h he))

/-- The compact spectral theorem, stated in terms of the positive
weak spectrum and the two diagonal quadratic forms. It is used only
to identify the infimum with an attained least eigenvalue. -/
def CompactResolution (hn : 7 ≤ N) (h : Uniformized N F) : Prop :=
  ∃ a, Selberg.Exhausts (positiveValues N F) a ∧
    ∀ u, Test (filledArea (area N) hn h) coords (filledTests N) u →
      ∃ c : ℕ → ℝ, (∀ n, c n ≠ 0 → 0 < a n) ∧
        HasSum (fun n => (c n)^2) (mass2 (filledArea (area N) hn h) u) ∧
        HasSum (fun n => a n*(c n)^2) (energy coords (filledArea (area N) hn h) u)

theorem least_eigenvalue {hn : 7 ≤ N} {h : Uniformized N F} (s : CompactResolution hn h) :
    IsLeast (positiveValues N F) (filledGap (area N) hn h) := by
  obtain ⟨a,ha,he⟩ := s
  obtain ⟨l,hl⟩ := Selberg.least_of_exhausts ha
  have hlower : l ≤ filledGap (area N) hn h := by
    apply le_csInf (both_nonempty hn h).2
    rintro _ ⟨u,hu,rfl⟩
    apply (le_div_iff₀ hu.norm).mpr
    obtain ⟨c,hc,hm,hd⟩ := he u hu
    apply hasSum_le _ (hm.mul_left l) hd
    intro i
    by_cases hi : c i = 0
    · simp [hi]
    refine mul_le_mul_of_nonneg_right (hl.2 ?_) (sq_nonneg _)
    rw [ha.2]
    exact ⟨⟨i,rfl⟩,hc i hi⟩
  have hupper : filledGap (area N) hn h ≤ l :=
    csInf_le ⟨0,fun r hr => quotients_nn r hr⟩ (positive_quotient hn h hl.1)
  rwa [le_antisymm hupper hlower]

end Surface
end Fill

