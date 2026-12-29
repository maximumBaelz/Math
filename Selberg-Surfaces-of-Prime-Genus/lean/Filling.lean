import NonemptyTest
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

open Asymptotics
variable {N : ℕ} [NeZero N] {F : X → ℝ}

/-- We use the two variational definitions. Both sets of quotients are
nonempty, even before taking an infimum or invoking any spectral theorem. -/
theorem both_nonempty (hn : 7 ≤ N) (h : Uniformized N F) :
    (quotients (cuspArea (area N)) coords (tests N)).Nonempty ∧
    (quotients (filledArea (area N) hn h) coords (filledTests N)).Nonempty := by
  obtain ⟨_,u,hu,rfl⟩ := Witness.available hn h
  have hm : 0 < metric F := lt_trans (by positivity) (explicit_gain hn h)
  obtain ⟨hc,hb⟩ := regularity (by omega : 0 < N) hu.mem
  obtain ⟨v,hv,_⟩ := test_on_cusp (e := cuspArea (area N)) (R := tests N)
    hu hm (fun z => (ratio_bound hn h z).1) (shifted hu.mem.1) hc.aestronglyMeasurable hb
  exact ⟨⟨_,v,hv,rfl⟩, ⟨_,u,hu,rfl⟩⟩

/-- Comparison and strict gain at each level, without a lattice minimum
evaluation, spectral transfer, or the existence of a minimizing function. -/
theorem comparison_at_level (hn : 7 ≤ N) (h : Uniformized N F) :
    metric F * cuspGap (area N) N ≤ filledGap (area N) hn h ∧
    factor N constant ≤ metric F ∧
    1 + coefficient/(N:ℝ)^2 < factor N constant ∧
    π^2 ≤ coefficient ∧
    (1/4 ≤ cuspGap (area N) N →
      1/4 + coefficient/(4*(N:ℝ)^2) < filledGap (area N) hn h) := by
  have ht := (both_nonempty hn h).2
  have hg := metric_lower (buildLevel (by omega) h) hn constant_pos
  exact ⟨compare _ hn h ht,hg.2,hg.1,pi_bound,from_cusp hn h ht⟩

theorem explicit_bound (hn : 7 ≤ N) (h : Uniformized N F)
    (hg : 1/4 ≤ cuspGap (area N) N) :
    1/4 + π^2/(4*(N:ℝ)^2) < filledGap (area N) hn h :=
  strictly_above hn h (Witness.available hn h) hg

/-- Original constant, conditional only on the metric model and the
classical lattice evaluation. The cusp bound is an implication. -/
theorem quantitative_B (hn : 7 ≤ N) (h : Uniformized N F) (hk : RankinValue) :
    metric F * cuspGap (area N) N ≤ filledGap (area N) hn h ∧
    factor N L₃ ≤ metric F ∧ 1+45*L₃/(N:ℝ)^2 < factor N L₃ ∧
    (1/4 ≤ cuspGap (area N) N → 1/4 + 45*L₃/(4*(N:ℝ)^2) < filledGap (area N) hn h) :=
  precise hn h (Witness.available hn h) hk

/-- If an exceptional value occurred, only that eigenspace would be needed.
Its character and all eigenvalues at good primes are constructed. -/
theorem from_maass (hn : 7 ≤ N) (h : Uniformized N F)
    (s : InputS)
    (exc : cuspGap (area N) N < 1/4 → ∃ f, Lift.principalForm N f (cuspGap (area N) N))
    (ops : cuspGap (area N) N < 1/4 → Nonempty (Lift.Space (N^2) (cuspGap (area N) N))) :
    1/4 ≤ cuspGap (area N) N ∧
    1/4 + π^2/(4*(N:ℝ)^2) < filledGap (area N) hn h ∧
    (RankinValue → 1/4 + 45*L₃/(4*(N:ℝ)^2) < filledGap (area N) hn h) := by
  have hg : 1/4 ≤ cuspGap (area N) N := by
    by_contra! he
    obtain ⟨p⟩ := ops he
    exact he.not_ge (Lift.spectral (by omega : 0 < N) s exc p)
  exact ⟨hg,explicit_bound hn h hg,fun hk => (quantitative_B hn h hk).2.2.2 hg⟩

end Surface
end Fill

