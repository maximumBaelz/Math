import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree

/-! The two Maass inputs are parameters. Only trivial character and real eigenvalues
are needed. The underlying functions are extended off the upper half-plane arbitrarily. -/
set_option autoImplicit false
noncomputable section
namespace Selberg
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff

abbrev TestFn := ℂ → ℂ

/-- Smooth, nonzero on the open half-plane, with the nonnegative Laplace convention. -/
def Eigen (f : TestFn) (μ : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} ∧
  (∃ z : ℍ, f z ≠ 0) ∧
  ∀ z : ℍ, -((z.im : ℂ)^2) * (Δ f) z = (μ : ℂ) * f z

def point (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

/-- A bounded trivial-character cusp eigenfunction. The common integration
period is the level. The slash action has weight zero. -/
def Cusp (M : ℕ) (f : TestFn) (μ : ℝ) : Prop :=
  Eigen f μ ∧
  (∀ g : SL(2, ℤ), (M : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z : ℍ) = f z) ∧
  (∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C) ∧
  ∀ (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y),
    (∫ x in (0 : ℝ)..(M : ℝ), f (g • point x y hy : ℍ)) = 0

/-- Prime Hecke eigen-equation including the zero extension at bad primes. -/
def HeckeEq (M l : ℕ) (f : TestFn) (c : ℂ) : Prop :=
  ∀ z : ℍ,
    ((Real.sqrt l : ℂ)⁻¹) *
      ((if l ∣ M then 0 else f ((l : ℂ) * z)) +
       ∑ b ∈ Finset.range l, f (((z : ℂ) + b) / l)) = c * f z

def Good (M : ℕ) (f : TestFn) : Prop :=
  ∀ l : ℕ, l.Prime → ¬ l ∣ M → ∃ c : ℂ, HeckeEq M l f c

/-- These two statements are the precise external spectral hypotheses used here. -/
def InputS : Prop :=
  ∀ (M : ℕ) (f : TestFn) (μ : ℝ), 0 < M → Cusp M f μ → Good M f →
    ∃ t : ℝ, μ = 1/4 + t^2

def InputU : Prop :=
  ∀ (M l : ℕ) (f : TestFn) (c : ℂ), 0 < M → l.Prime → l ∣ M →
    Cusp M f (1/4) → HeckeEq M l f c → c = 0 ∨ ∃ m : ℕ, 0 < m ∧ c^m = 1

/-- The newform predicate is a parameter shared by the spectral transfer and
Atkin-Lehner theorem. No formalized theory of new vectors is presumed. -/
abbrev Primitive := ℕ → TestFn → Prop

def AtkinLehner (New : Primitive) : Prop :=
  ∀ (M l : ℕ) (f : TestFn) (μ : ℝ), 0 < M → Squarefree M → l.Prime → l ∣ M →
    Cusp M f μ → Good M f → New M f →
    ∃ c : ℂ, HeckeEq M l f c ∧
      (c = (Real.sqrt l : ℂ)⁻¹ ∨ c = -(Real.sqrt l : ℂ)⁻¹)

theorem spectral_lower (s : InputS) {M : ℕ} {f : TestFn} {μ : ℝ}
    (hM : 0 < M) (hc : Cusp M f μ) (hg : Good M f) : 1/4 ≤ μ := by
  obtain ⟨t, ht⟩ := s M f μ hM hc hg
  exact ht.symm ▸ le_add_of_nonneg_right (sq_nonneg t)

/-- Neither sign of the normalized bad-prime eigenvalue is zero or torsion. -/
theorem bad_prime_non_torsion {l : ℕ} (hl : l.Prime) {c : ℂ}
    (h : c = (Real.sqrt l : ℂ)⁻¹ ∨ c = -(Real.sqrt l : ℂ)⁻¹) :
    ¬ (c = 0 ∨ ∃ m : ℕ, 0 < m ∧ c^m = 1) := by
  have h1 : 1 < (l : ℝ) := by exact_mod_cast hl.one_lt
  have hr : 1 < Real.sqrt (l : ℝ) := by
    have lt := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) h1
    rwa [Real.sqrt_one] at lt
  have hp : 0 < Real.sqrt (l : ℝ) := lt_trans zero_lt_one hr
  have hc : ‖c‖ = (Real.sqrt (l : ℝ))⁻¹ := by
    rcases h with rfl | rfl <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hn : 0 < ‖c‖ := by rw [hc]; exact inv_pos.mpr hp
  have hs : ‖c‖ < 1 := by rw [hc]; exact inv_lt_one_of_one_lt₀ hr
  rintro (hz | ⟨m, hm, he⟩)
  · rw [hz, norm_zero] at hn
    exact lt_irrefl _ hn
  · have hlt := pow_lt_one₀ hn.le hs hm.ne'
    rw [← norm_pow, he, norm_one] at hlt
    exact lt_irrefl _ hlt

theorem spectral_strict (s : InputS) (u : InputU) {New : Primitive}
    (al : AtkinLehner New) {M l : ℕ} {f : TestFn} {μ : ℝ}
    (hM : 0 < M) (hs : Squarefree M) (hl : l.Prime) (hd : l ∣ M)
    (hc : Cusp M f μ) (hg : Good M f) (hn : New M f) : 1/4 < μ := by
  refine lt_of_le_of_ne (spectral_lower s hM hc hg) ?_
  intro eq
  subst μ
  obtain ⟨c, he, hsign⟩ := al M l f _ hM hs hl hd hc hg hn
  exact bad_prime_non_torsion hl hsign (u M l f c hM hl hd hc he)

end Selberg

