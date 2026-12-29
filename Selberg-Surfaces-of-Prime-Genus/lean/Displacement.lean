import LargeTrace
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! Metric interpretation of the trace cut-off. -/
set_option autoImplicit false
noncomputable section
namespace Selberg
open Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-- The trace bound for displacement is derived directly from the Poincaré metric. -/
theorem trace_displacement (g : GL (Fin 2) ℝ) (hd : g.val.det = 1) (z : ℍ) :
    |g.val.trace| ≤ 2 * Real.cosh (dist (g • z) z / 2) := by
  have hg : g.det.val = 1 := hd
  have hden := norm_pos_iff.mpr (denom_ne_zero g z)
  have hy := z.im_pos
  have hi : Real.sqrt ((g • z).im * z.im) = z.im / ‖denom g z‖ := by
    rw [im_smul_eq_div_normSq, hg, abs_one, one_mul, ← Complex.sq_norm]
    rw [div_mul_eq_mul_div, ← sq, ← div_pow, Real.sqrt_sq (div_pos hy hden).le]
  let v : ℂ := ((↑(g • z : ℍ) : ℂ) - conj (z : ℂ)) * denom g z
  have hv : v.im = g.val.trace * z.im := by
    dsimp [v]
    rw [sub_mul, coe_smul_of_det_pos (by rw [hg]; exact zero_lt_one),
        div_mul_cancel₀ _ (denom_ne_zero g z)]
    simp [num, denom, Matrix.trace_fin_two]
    ring
  have he : 2 * Real.cosh (dist (g • z) z / 2) * z.im = ‖v‖ := by
    rw [cosh_half_dist, hi, Complex.dist_eq]
    unfold v
    rw [norm_mul]
    field_simp
  apply (mul_le_mul_iff_left₀ hy).mp
  rw [he, ← abs_of_pos hy, ← abs_mul, ← hv]
  exact Complex.abs_im_le_norm v

/-- An effective element of the real group remains nonscalar at the second
ramified prime. This is a separate input only for the displacement refinement. -/
def FaithfulSecond (Q : Family) : Prop :=
  ∀ (q p : ℕ) [Fact p.Prime] (Γ : Lattice), Q q p Γ →
    ∀ g ∈ Γ, ∀ z : ℍ, g • z ≠ z →
      ∃ t : ℤ, (SpecialLinearGroup.mapGL ℝ g).val.trace = t ∧
        ∃ w : LocalUnit p t, ∀ x : ℚ_[p], w.u ≠ @algebraMap ℚ_[p] w.D _ w.div.toSemiring w.alg x

/-- No nontrivial projective move has length at most R anywhere in ℍ. -/
def LongMoves (Γ : Lattice) (R : ℝ) : Prop :=
  ∀ g ∈ Γ, ∀ z : ℍ, g • z ≠ z → R < dist (g • z) z

theorem large_displacement {Q : Family} (tr : TraceInput Q) (faith : FaithfulSecond Q)
    {p T : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpT : T^2 < p)
    (hm : p ≡ 1 [MOD modulus T]) {Γ : Lattice} (hΓ : Q 13 p Γ)
    {R : ℝ} (hR : 2 * Real.cosh (R/2) < T) : LongMoves Γ R := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro g hg z hmove
  obtain ⟨t, ht, w, hw⟩ := faith 13 p Γ hΓ g hg z hmove
  have ht2 : 2 < |t| := by
    rcases lt_trichotomy |t| 2 with lt | eq | gt
    · obtain ⟨s, hs, ⟨v⟩⟩ := tr 13 p Γ hΓ g hg
      have hst : s = t := by exact_mod_cast hs.symm.trans ht
      subst s
      exact (no_small_trace (Or.inl rfl) (abs_lt.mp lt).1 (abs_lt.mp lt).2 v).elim
    · let := w.div
      let := w.alg
      have hsq : t^2 = 4 := by nlinarith [sq_abs t]
      have hsq' : (t : ℚ_[p])^2 = 4 := by exact_mod_cast hsq
      have hr : ((t : ℚ_[p])/2)^2 - t*((t : ℚ_[p])/2) + 1 = 0 := by
        linear_combination -hsq'/4
      obtain ⟨x,hx⟩ := scalar_of_split w.u (t : ℚ_[p]) _ hr w.characteristic
      exact (hw x hx).elim
    · exact gt
  have big : (T : ℝ) < |(t : ℝ)| := by exact_mod_cast trace_escape hp2 hpT hm w ht2
  have htr := trace_displacement (SpecialLinearGroup.mapGL ℝ g) (by simp) z
  rw [ht] at htr
  change |(t : ℝ)| ≤ 2 * Real.cosh (dist (g • z) z / 2) at htr
  by_contra! h
  have hcos : Real.cosh (dist (g • z) z / 2) ≤ Real.cosh (R/2) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ dist (g • z) z / 2),
        abs_of_nonneg (by linarith [dist_nonneg (x := g • z) (y := z)] : 0 ≤ R/2)]
    linarith
  linarith

/-- The genus bound and the distance threshold are prescribed independently. -/
theorem large_quotient {Q : Family} (build : Construction Q) (tr : TraceInput Q)
    (vol : VolumeInput Q) (gb : GaussBonnet) (faith : FaithfulSecond Q)
    (B : ℕ) (R : ℝ) :
    ∃ (p : ℕ) (Γ : Lattice), B < p ∧ p.Prime ∧ 13 ≠ p ∧ Q 13 p Γ ∧
      ClosedSurface Γ ∧ HasGenus Γ p ∧ LongMoves Γ R := by
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * Real.cosh (R/2))
  have hn : modulus T ≠ 0 := (Nat.mul_pos (by decide : 0 < 8) (Nat.factorial_pos _)).ne'
  obtain ⟨p, hp, hgt, hm⟩ := Nat.exists_prime_gt_modEq_one (B + T^2 + 13) hn
  have h13 : Nat.Prime 13 := by decide
  have hne : 13 ≠ p := by omega
  obtain ⟨Γ, hΓ, hd, hk⟩ := build 13 p h13 hp hne
  have cl := closed_of_trace tr h13 (Or.inl rfl) hΓ hd hk
  have gen := genus_of_pair vol gb hp h13 hp hne rfl hΓ cl
  exact ⟨p, Γ, by omega, hp, hne, hΓ, cl, gen,
    large_displacement tr faith hp (by omega) (by omega) hm hΓ hT⟩

theorem large_weak {Q : Family} {New : Primitive} (build : Construction Q)
    (tr : TraceInput Q) (vol : VolumeInput Q) (gb : GaussBonnet) (first : FirstExists)
    (jl : Transfer Q New) (s : InputS) (faith : FaithfulSecond Q) (B : ℕ) (R : ℝ) :
    ∃ (p : ℕ) (Γ : Lattice) (μ : ℝ), B < p ∧ p.Prime ∧ ClosedSurface Γ ∧
      HasGenus Γ p ∧ First Γ μ ∧ 1/4 ≤ μ ∧ LongMoves Γ R := by
  obtain ⟨p, Γ, hB, hp, hne, hΓ, cl, gen, hm⟩ := large_quotient build tr vol gb faith B R
  obtain ⟨μ, hμ⟩ := first Γ cl
  exact ⟨p, Γ, μ, hB, hp, cl, gen, hμ, spectrum_weak jl s (by decide) hp hne hΓ cl hμ.1, hm⟩

theorem large_strict {Q : Family} {New : Primitive} (build : Construction Q)
    (tr : TraceInput Q) (vol : VolumeInput Q) (gb : GaussBonnet) (first : FirstExists)
    (jl : Transfer Q New) (s : InputS) (u : InputU) (al : AtkinLehner New)
    (faith : FaithfulSecond Q) (B : ℕ) (R : ℝ) :
    ∃ (p : ℕ) (Γ : Lattice) (μ : ℝ), B < p ∧ p.Prime ∧ ClosedSurface Γ ∧
      HasGenus Γ p ∧ First Γ μ ∧ 1/4 < μ ∧ LongMoves Γ R := by
  obtain ⟨p, Γ, hB, hp, hne, hΓ, cl, gen, hm⟩ := large_quotient build tr vol gb faith B R
  obtain ⟨μ, hμ⟩ := first Γ cl
  exact ⟨p, Γ, μ, hB, hp, cl, gen, hμ,
    spectrum_strict jl s u al (by decide) hp hne hΓ cl hμ.1, hm⟩

end Selberg

