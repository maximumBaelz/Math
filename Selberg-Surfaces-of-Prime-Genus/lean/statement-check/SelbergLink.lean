import Challenge
import SelbergResults

/-!
# From the public GL(n) statement to the Selberg construction

We use only definitions from Challenge.lean. The proofs
below do not apply the proof stub of any challenge theorem. The hypothesis
of each transfer is explicit. In particular, no replay of the upstream
solution is claimed by this file.

Upstream: constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451.
Challenge.lean SHA-256: 7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace SelbergLink
open UpperHalfPlane
open MainClauses.ArithmeticGeometry.MaassFormsAdelic

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {μ : ℂ} {f : ℍ → ℂ} {a : ℕ → ℂ}

theorem input_iff :
    FiniteCoverTheory.Statement.IsMaassEigenform χ μ f a ↔
      Interface.FiniteCoverTheory.Statement.IsMaassEigenform χ μ f a := by
  constructor <;> intro h <;>
    exact ⟨⟨h.smooth,h.laplace,h.modular,h.growth,h.cuspidal⟩,h.ne_zero,h.hecke⟩

theorem maass_iff :
    GeneralLinearForms.MainStatements₂.Classical2.IsMaassForm χ μ f ↔
      Interface.GeneralLinearForms.MainStatements₂.Classical2.IsMaassForm χ μ f := by
  constructor <;> intro h <;>
    exact ⟨h.smooth,h.laplace,h.modular,h.growth,h.cuspidal⟩

theorem output_iff {t : ℝ} :
    GeneralLinearForms.MainStatements₂.Classical2.IsEigenform (.maass t) χ f a ↔
      Interface.GeneralLinearForms.MainStatements₂.Classical2.IsEigenform (.maass t) χ f a := by
  constructor
  · intro h
    exact ⟨h.pos,maass_iff.mp h.form,h.ne,h.eigen⟩
  · intro h
    exact ⟨h.pos,maass_iff.mpr h.form,h.ne,h.eigen⟩

/-- The exact good-prime component needed by the paper. -/
def GoodClause {M : ℕ} (ψ : DirichletCharacter ℂ M) : Prop :=
  ∀ (u : ℍ → ℂ) (b : ℕ → ℂ) (v : ℂ),
    FiniteCoverTheory.Statement.IsMaassEigenform ψ v u b ↔
      ∃ t : ℝ, v = 1/4 + (t : ℂ)^2 ∧
        GeneralLinearForms.MainStatements₂.Classical2.IsEigenform (.maass t) ψ u b

theorem good_iff : GoodClause χ ↔ Interface.EigenformsClause χ := by
  unfold GoodClause Interface.EigenformsClause
  simp only [input_iff,output_iff]

theorem bad_iff : Eigenvalues χ ↔ Interface.Eigenvalues χ := by
  unfold Eigenvalues Interface.Eigenvalues
  simp only [maass_iff]
  rfl

/-- These are the two fields actually used, in the upstream vocabulary. -/
def Fields : Prop := ∀ M > 0, ∀ ψ : DirichletCharacter ℂ M, GoodClause ψ ∧ Eigenvalues ψ

theorem fields_iff : Fields ↔ Interface.Forms := by
  unfold Fields Interface.Forms
  simp only [good_iff, bad_iff]

/-- The weak inequality only needs the first component at a sparse set of levels. -/
theorem weak (vol : Selberg.CovolumeFormula) (gb : Selberg.GaussBonnet)
    (sp : Selberg.CompactSpectrum) (jl : Selberg.NewTrace.Correspondence)
    (h : {p : ℕ | p.Prime ∧ GoodClause (1 : DirichletCharacter ℂ (13*p))}.Infinite)
    (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ Selberg.HasGap p (fun v => 1/4 ≤ v) := by
  apply Selberg.original_question vol gb sp jl _ B
  simpa only [good_iff] using h

/-- Input sufficient for Problem 1.3. No bad-prime assertion is involved. -/
def S : Prop := ∀ M > 0, ∀ ψ : DirichletCharacter ℂ M, GoodClause ψ

theorem s_iff : S ↔ Interface.FirstClause := by
  unfold S Interface.FirstClause
  simp only [good_iff]

/-- Every prime genus, using only the forward direction of spectral transfer. -/
theorem selberg_bound (vol : Selberg.CovolumeFormula) (gb : Selberg.GaussBonnet)
    (sp : Selberg.CompactSpectrum) (jl : Selberg.SpectralTransfer) (s : S)
    {p : ℕ} (hp : p.Prime) : Selberg.HasGap p (fun v => 1/4 ≤ v) :=
  Selberg.from_spectrum Selberg.constructed_orders vol gb sp
    (fun hΓ hμ => Selberg.transferred_gap jl (s_iff.mp s) hΓ hμ) hp

theorem original_problem (vol : Selberg.CovolumeFormula) (gb : Selberg.GaussBonnet)
    (sp : Selberg.CompactSpectrum) (jl : Selberg.SpectralTransfer) (s : S) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ Selberg.HasGap p (fun v => 1/4 ≤ v) :=
  Selberg.unbounded_of_prime (fun _ hp => selberg_bound vol gb sp jl s hp) B

open Fill Fill.Surface in
theorem filled_bound {n : ℕ} [NeZero n] (hn : 7 ≤ n) (m : ModularCover n)
    (pl : Plancherel n) (spec : CompactResolution hn m.uniformized) (s : S) :
    ∃ v, IsLeast (positiveValues n m.F) v ∧ 1/4 + 45*L₃/(4*(n:ℝ)^2) < v := by
  obtain ⟨v,hv,_,h⟩ := B_closed hn m (s_iff.mp s) pl spec
  exact ⟨v,hv,h⟩

theorem strong (vol : Selberg.CovolumeFormula) (gb : Selberg.GaussBonnet)
    (sp : Selberg.CompactSpectrum) (jl : Selberg.SpectralTransfer) (h : Fields) :
    (∀ p : ℕ, p.Prime → ∃ (Γ : Selberg.Lattice) (v : ℝ), Selberg.ClosedSurface Γ ∧
      Selberg.HasGenus Γ p ∧ IsLeast (Selberg.PosSpectrum Γ) v ∧ 1/4 < v) ∧
    Nonempty (Selberg.DiscriminantSequence (fun v => 1/4 < v)) :=
  Selberg.prime_and_sequence vol gb sp jl (fields_iff.mp h)

end SelbergLink

#print axioms SelbergLink.input_iff
#print axioms SelbergLink.maass_iff
#print axioms SelbergLink.output_iff
#print axioms SelbergLink.fields_iff
#print axioms SelbergLink.weak
#print axioms SelbergLink.s_iff
#print axioms SelbergLink.original_problem
#print axioms SelbergLink.filled_bound
#print axioms SelbergLink.strong

open Lean in
run_cmd do
  let checks := [``SelbergLink.input_iff, ``SelbergLink.maass_iff, ``SelbergLink.output_iff,
    ``SelbergLink.good_iff, ``SelbergLink.bad_iff, ``SelbergLink.fields_iff, ``SelbergLink.weak,
    ``SelbergLink.s_iff, ``SelbergLink.selberg_bound, ``SelbergLink.original_problem,
    ``SelbergLink.filled_bound, ``SelbergLink.strong]
  for n in checks do
    for ax in (← collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected principle {ax} in {n}"
  logInfo m!"PASS. All {checks.length} transfer lemmas use only the three standard principles."

