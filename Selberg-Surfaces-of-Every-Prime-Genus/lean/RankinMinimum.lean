import RankinOrbit

/-!
# The exponent-two hexagonal minimum

For s ≤ 2 every orbit of three terms is minimized at the hexagonal
point. For s > 2 each orbit can lose at most 4(s−2)/Q² relative to
the hexagon. On Q = 1 the stronger bound instead gives a gain of
3(s−2). Thus the six unit vectors more than compensate for the total
allowed loss, using only the crude bound ∑ 1/Q² ≤ 10. All sums here
are over signed pairs of integers.
-/

set_option autoImplicit false
noncomputable section
open UpperHalfPlane Set Real
namespace Fill.Surface
namespace Rankin
open Rows

lemma L₃_le_one : L₃ ≤ 1 := by
  let w (n : ℕ) : ℝ := 1 / (3*n+1 : ℝ)^2
  have h (n : ℕ) : 0 ≤ block n := by
    unfold block
    exact sub_nonneg.mpr (by gcongr; norm_num)
  have hw (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  have he (n : ℕ) : block n ≤ w n - w (n+1) := by
    unfold block w
    apply sub_le_sub_left
    push_cast
    gcongr 1 / (?_ : ℝ)^2
    linarith
  simpa [w,L₃] using (telescope h hw he).2

lemma hex_sum_bound : (∑' v, hexTerm v) ≤ 10 := by
  rw [show (∑' v, hexTerm v) = _ from hexagonal_value, zeta_two]
  have ht : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc
    _ = π^2 * L₃ := by ring
    _ ≤ π^2 * 1 := mul_le_mul_of_nonneg_left L₃_le_one (sq_nonneg _)
    _ ≤ 10 := by simpa using ht

def excess (z : ℍ) : ℝ := max (shape z - 2) 0

def credit (z : ℍ) : Row → ℝ := (shell 1).indicator (fun _ => 7 * excess z)

lemma credit_sum (z : ℍ) : HasSum (credit z) (42 * excess z) := by
  let _ := (shell_finite 1).fintype
  have hc : Fintype.card (shell 1) = 6 := by
    rw [← Nat.card_eq_fintype_card]
    exact reps_one
  rw [credit, ← hasSum_subtype_iff_indicator]
  change HasSum (fun _ : shell 1 => 7 * excess z) _
  have h := hasSum_fintype (fun _ : shell 1 => 7 * excess z)
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at h
  convert h using 1
  push_cast
  ring

lemma orbit_sum (z : ℍ) : HasSum (orbitSum z) (3 * epstein z) := by
  have h : HasSum (kernel z) (epstein z) := (unrestricted z).summable.hasSum
  have hr := (rotate.hasSum_iff).mpr h
  have hrr := (rotate.hasSum_iff).mpr hr
  rw [show 3 * epstein z = epstein z + epstein z + epstein z by ring]
  exact (h.add hr).add hrr

lemma coarse (z : ℍ) (v : Row) :
    (9/4 - 4*excess z)*hexTerm v ≤ orbitSum z v := by
  by_cases hv : v = 0
  · subst v
    simp [hexTerm,hexForm,orbitSum,rot,kernel]
  rw [orbit_normalized z hv]
  apply mul_le_mul_of_nonneg_right _ (by unfold hexTerm; positivity)
  rcases le_total (shape z) 2 with h|h
  · simpa [excess,max_eq_right (sub_nonpos.mpr h)] using (triple z hv).near h
  · simpa [excess,max_eq_left (sub_nonneg.mpr h)] using (triple z hv).far h

lemma orbit_lower (z : ℍ) (hx : z.re ∈ Icc (0 : ℝ) 1) (hy : 1/2 ≤ z.im) (v : Row) :
    (9/4 - 4*excess z)*hexTerm v + credit z v ≤ orbitSum z v := by
  by_cases hv : v ∈ shell 1
  · rw [credit, indicator_of_mem hv]
    rcases le_total (shape z) 2 with hs|hs
    · have he : excess z = 0 := max_eq_right (sub_nonpos.mpr hs)
      simpa only [he,mul_zero,add_zero] using coarse z v
    · have hn : v ≠ 0 := by
        intro h
        rw [h,mem_shell,normIndex] at hv
        norm_num at hv
      have hu : hexTerm v = 1 := by rw [hexTerm,hexForm_cast, mem_shell.mp hv]; norm_num
      have he : excess z = shape z-2 := max_eq_left (sub_nonneg.mpr hs)
      rw [orbit_normalized z hn,hu,mul_one,mul_one,he]
      linarith [(triple z hn).short (short_le z hx hy hv) hs]
  · rw [credit, indicator_of_notMem hv, add_zero]
    exact coarse z v

theorem on_strip (z : ℍ) (hx : z.re ∈ Icc (0 : ℝ) 1) (hy : 1/2 ≤ z.im) :
    epstein hex ≤ epstein z := by
  have h := hasSum_le (orbit_lower z hx hy)
    ((hex_summable.hasSum.mul_left _).add (credit_sum z)) (orbit_sum z)
  have h0 : 0 ≤ excess z := le_max_right _ _
  rw [epstein_hex]
  linarith [mul_le_mul_of_nonneg_left hex_sum_bound h0]

lemma invariant (g : G) (z : ℍ) : epstein (g • z) = epstein z := by
  rw [epstein_eq,epstein_eq,Rows.modular]

/-- Unrestricted minimization, proved here at exponent two. -/
theorem minimal : Minimal := by
  intro z
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← invariant g z]
  have hy := (height hg).le
  obtain ⟨hl,hu⟩ := abs_le.mp hg.2
  rcases le_total 0 (g • z : ℍ).re with hx|hx
  · exact on_strip _ ⟨hx, by linarith⟩ hy
  · rw [← invariant ModularGroup.T (g • z)]
    apply on_strip
    · rw [ModularGroup.re_T_smul]
      exact ⟨by linarith, by linarith⟩
    · rw [ModularGroup.im_T_smul]
      exact hy

end Rankin

/-- The numerical lattice identity used in the sharp metric estimate. -/
theorem rankinValue : RankinValue := rankinValue_of_minimal Rankin.minimal

end Fill.Surface
