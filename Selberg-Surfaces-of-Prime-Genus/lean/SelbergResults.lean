import PrimeResults
import MetricLimit
import OrthogonalTrace

/-!
# Main conclusions in the classical formulations

This file is an entry point to the two constructions. The first only
needs inclusion of spectral support. The second uses the H¹ form norm.
-/
set_option autoImplicit false
noncomputable section
namespace Selberg
open NewTrace

/-- Only the forward part of spectral transfer. -/
def SpectralTransfer : Prop := ∀ q r Γ, orderFamily q r Γ →
  PosSpectrum Γ ⊆ OrthogonalSpectrum q r

theorem forward_transfer (h : Correspondence) : SpectralTransfer :=
  fun q r Γ hΓ => ((correspondence_iff_orthogonal.mp h) q r Γ hΓ).subset

theorem transferred_gap (jl : SpectralTransfer) (s : Interface.FirstClause)
    {q r Γ μ} (hΓ : orderFamily q r Γ) (hμ : μ ∈ PosSpectrum Γ) :
    1/4 ≤ μ := by
  have hm := jl _ _ _ hΓ hμ
  obtain ⟨_,v,hv,_⟩ := hm
  exact weak_trivial (Nat.mul_pos hΓ.1.pos hΓ.2.1.pos)
    (s _ (Nat.mul_pos hΓ.1.pos hΓ.2.1.pos) 1) hv

theorem transferred_strict (jl : SpectralTransfer) (gln : Interface.Forms)
    {q r Γ μ} (hΓ : orderFamily q r Γ) (hμ : μ ∈ PosSpectrum Γ) :
    1/4 < μ := by
  refine (transferred_gap jl (Interface.firstClause gln) hΓ hμ).lt_of_ne ?_
  intro he
  have ht := jl _ _ _ hΓ hμ
  rw [← spectrum_eq_orthogonal hΓ.1 hΓ.2.1 hΓ.2.2.1, ← he] at ht
  exact exclude_endpoint (Interface.inputU gln) hΓ.1 hΓ.2.1 ht

theorem prime_and_sequence (vol : CovolumeFormula) (gb : GaussBonnet)
    (sp : CompactSpectrum) (jl : SpectralTransfer) (gln : Interface.Forms) :
    (∀ p : ℕ, p.Prime → ∃ (Γ : Lattice) (μ : ℝ), ClosedSurface Γ ∧
      HasGenus Γ p ∧ IsLeast (PosSpectrum Γ) μ ∧ 1/4 < μ) ∧
    Nonempty (DiscriminantSequence (fun μ => 1/4 < μ)) := by
  have gap := @transferred_strict jl gln
  exact ⟨fun _ hp => from_spectrum (P := fun μ => 1/4 < μ) constructed_orders vol gb sp
    (fun hΓ hμ => gap hΓ hμ) hp,
    growing_product constructed_orders vol gb sp (fun hΓ hμ => gap hΓ hμ)⟩

end Selberg

namespace Fill.Surface
open Filter Real
/-- Demand a genuinely large genus and retain an attained least
positive weak eigenvalue. Genus is supplied by the finite-area
Gauss–Bonnet identity on this family. -/
theorem B_unbounded (M : ∀ n : ℕ, 7 ≤ n → ModularCover n) (g : ℕ → ℕ)
    (gb : ∀ n : ℕ, 7 ≤ n → (quotientArea n).real Set.univ =
       2 * π * (2 * (g n : ℝ) - 2 + Nat.card (PrincipalCusps n)))
    (s : Interface.FirstClause) (pl : ∀ (n : ℕ) [NeZero n], 7 ≤ n → Plancherel n)
    (sp : ∀ (n : ℕ) [NeZero n] (h : 7 ≤ n), CompactResolution h (M n h).uniformized)
    (B : ℕ) :
    ∃ (n : ℕ) (h : 7 ≤ n), let _ : NeZero n := ⟨by omega⟩;
      B < g n ∧ ∃ μ, IsLeast (positiveValues n (M n h).F) μ ∧
      1/4 + 45*L₃/(4*(n:ℝ)^2) < μ := by
  obtain ⟨n, hn, hg⟩ := ((eventually_ge_atTop (7:ℕ)).and
    (compactGenus_tendsto.eventually (eventually_gt_atTop (B:ℝ)))).exists
  let : NeZero n := ⟨by omega⟩
  have hcast := genus_eq_of_gaussBonnet (by omega : 2 < n) (gb n hn)
  rw [← hcast] at hg
  obtain ⟨μ, hm, _, hu⟩ := B_closed hn (M n hn) s (pl n hn) (sp n hn)
  exact ⟨n,hn,by exact_mod_cast hg, μ, hm, hu⟩

end Fill.Surface


namespace Fill.Surface
open Real UpperHalfPlane ModularGroup

/-- The elementary bound on page 3 using the disk and the height of a
fundamental-domain representative alone. No Eisenstein minimum is needed. -/
theorem elementary_ratio {N : ℕ} [NeZero N] (m : ModularCover N) :
    let t := π * Real.sqrt 3 / (N:ℝ)
    1 < (sinh t / t)^2 ∧ (sinh t / t)^2 ≤ ⨅ z : ℍ, m.squaredRatio z := by
  let t := π * Real.sqrt 3 / (N:ℝ)
  have hn := NeZero.pos N
  have ht : 0 < t := by unfold t; positivity
  change 1 < (sinh t / t)^2 ∧ (sinh t / t)^2 ≤ ⨅ z : ℍ, m.squaredRatio z
  rw [← exp_h ht]
  refine ⟨Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (h_pos ht)), ?_⟩
  obtain ⟨c,hc,hd⟩ := disk_estimate hn m.uniformized
  apply le_ciInf
  intro z
  rw [m.squaredRatio_eq]
  let p := pr z
  have hy : Real.sqrt 3 / 2 ≤ (rep p).im := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [three_le_four_mul_im_sq_of_mem_fd (good p)]⟩
  have hty : t ≤ A N * (rep p).im := by
    have eq : t = A N * (Real.sqrt 3 / 2) := by unfold t A; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left hy (A_pos hn).le
  obtain ⟨σ,low,high,eq⟩ := hd p
  have h₁ := (disk_bounds ht hc hty low high eq).1
  have h₂ := h_mono ht (ht.trans_le hty) hty
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h₂.trans h₁) (by norm_num))

end Fill.Surface
