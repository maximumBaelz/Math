import Area
import Forms
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

open Asymptotics
variable {N : ℕ} [NeZero N] {F : X → ℝ}

/-- The entire leading coefficient, specified by an explicit lattice infimum. -/
def coefficient := 45 * constant

theorem expanded : coefficient = 4 * π^2 * minimum / 3 := by
  unfold coefficient constant
  ring

theorem asymptotic {f : ℕ → X → ℝ} (hu : ∀ n, 7 ≤ n → Uniformized n (f n)) :
    (fun n : ℕ => metric (f n) - (1+coefficient/(n:ℝ)^2)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)⁻¹)^4) :=
  sharp constant_pos (fun n hn => ⟨buildLevel (by omega) (hu n hn)⟩)

/-- A bound for every admissible nonzero centered smooth test, without
assuming that any infimum is attained or that the test class is nonempty. -/
theorem each_test (hn : 7 ≤ N) (h : Uniformized N F) {u : ℍ → ℝ}
    (hu : Test (filledArea (area N) hn h) coords (filledTests N) u) :
    metric F * cuspGap (area N) N ≤
      energy coords (filledArea (area N) hn h) u / mass2 (filledArea (area N) hn h) u := by
  have ht : hasTest (area N) hn h := ⟨_,u,hu,rfl⟩
  exact (compare (area N) hn h ht).trans ((le_div_iff₀ hu.norm).mpr (by_definition hu))

theorem from_cusp (hn : 7 ≤ N) (h : Uniformized N F) (ht : hasTest (area N) hn h)
    (hg : 1/4 ≤ cuspGap (area N) N) :
    1/4 + coefficient/(4*(N:ℝ)^2) < filledGap (area N) hn h := by
  calc
    _ = (1+45*constant/(N:ℝ)^2)*(1/4) := by unfold coefficient; ring
    _ < metric F * (1/4) := mul_lt_mul_of_pos_right (metric_gain hn h) (by norm_num)
    _ ≤ metric F * cuspGap (area N) N := mul_le_mul_of_nonneg_left hg (metric_nonneg F)
    _ ≤ _ := compare (area N) hn h ht

theorem strictly_above (hn : 7 ≤ N) (h : Uniformized N F) (ht : hasTest (area N) hn h)
    (hg : 1/4 ≤ cuspGap (area N) N) :
    1/4 + π^2/(4*(N:ℝ)^2) < filledGap (area N) hn h :=
  lt_of_le_of_lt (add_le_add_right (div_le_div_of_nonneg_right pi_bound
    (by positivity : 0 ≤ 4*(N:ℝ)^2)) _) (from_cusp hn h ht hg)

/-- Precisely the remaining numerical identity needed for the original coefficient. -/
def RankinValue : Prop := minimum = 135*L₃/(4*π^2)

theorem recover (hk : RankinValue) : constant = L₃ := by
  unfold constant
  rw [show minimum = _ from hk]
  have := Real.pi_pos
  field_simp

theorem precise_asymptotic (hk : RankinValue) {f : ℕ → X → ℝ}
    (hu : ∀ n, 7 ≤ n → Uniformized n (f n)) :
    (fun n : ℕ => metric (f n) - (1+45*L₃/(n:ℝ)^2)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)⁻¹)^4) := by
  simpa only [coefficient,recover hk] using asymptotic hu

theorem precise (hn : 7 ≤ N) (h : Uniformized N F) (ht : hasTest (area N) hn h)
    (hk : RankinValue) :
    metric F * cuspGap (area N) N ≤ filledGap (area N) hn h ∧
    factor N L₃ ≤ metric F ∧ 1+45*L₃/(N:ℝ)^2 < factor N L₃ ∧
    (1/4 ≤ cuspGap (area N) N → 1/4 + 45*L₃/(4*(N:ℝ)^2) < filledGap (area N) hn h) := by
  have hh := metric_lower (buildLevel (by omega) h) hn constant_pos
  rw [recover hk] at hh
  exact ⟨compare (area N) hn h ht, hh.2, hh.1,fun hg => by
    simpa only [coefficient,recover hk] using from_cusp hn h ht hg⟩

theorem spectral_application (hn : 7 ≤ N) (h : Uniformized N F) (ht : hasTest (area N) hn h)
    (s : InputS)
    (exc : cuspGap (area N) N < 1/4 → ∃ f, Lift.principalForm N f (cuspGap (area N) N))
    (p : Lift.Space (N^2) (cuspGap (area N) N)) :
    1/4 + π^2/(4*(N:ℝ)^2) < filledGap (area N) hn h ∧
    (RankinValue → 1/4 + 45*L₃/(4*(N:ℝ)^2) < filledGap (area N) hn h) := by
  have hg := Lift.spectral (by omega : 0 < N) s exc p
  exact ⟨strictly_above hn h ht hg, fun hk => (precise hn h ht hk).2.2.2 hg⟩

end Surface
end Fill

