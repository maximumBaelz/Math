import Maass
import CuspTransfer
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ModularForms.Basic

set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff Real

/-!
Local projections from constantterm/gln, Challenge.lean, revision
9924a353b78b2920c20fdf585ae0e302d6206451 (Apache-2.0).  The names below
are scoped to Interface. This file does not import the gln project.
Only the fields used by the proof are retained, and no theorem of gln
is asserted here. All applications take the fields as arguments.
-/
namespace Interface

namespace FiniteCoverTheory.Statement
variable {N : ℕ} (χ : DirichletCharacter ℂ N)

-- Challenge 18060–18070.
structure IsMaassForm (μ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -z.im ^ 2 * Δ (f ∘ ofComplex) z = μ * f z
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth (γ : SL(2, ℤ)) : ∃ n : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ n
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

structure IsMaassEigenform (μ : ℂ) (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop extends IsMaassForm χ μ f where
  ne_zero : f ≠ 0
  hecke (p : ℕ) : p.Prime → ¬p ∣ N → ∀ z : ℍ,
    (χ p * f (ofComplex (p * z)) + ∑ b ∈ .range p, f (ofComplex ((z + b) / p))) / √p = a p * f z

end FiniteCoverTheory.Statement

namespace GeneralLinearForms.MainStatements₂.Classical2

-- Challenge 20454–20463.
structure IsMaassForm {N : ℕ} (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = μ * f z
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth (γ : SL(2, ℤ)) : ∃ n : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ n
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

inductive Kind | hol (w : ℕ) | maass (t : ℝ)

def Kind.k : Kind → ℤ | .hol w => w + 1 | .maass _ => 0

-- Challenge 20486–20492 and 20500–20504.
variable (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ)

def IsForm : Prop := match κ with
  | .hol w => (∃ g : CuspForm (Gamma1 N) (w + 1), ⇑g = f) ∧ ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1) ^ (w + 1) * f z
  | .maass t => IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f

def hecke (p : ℕ) (z : ℍ) : ℂ := (χ p * (p : ℂ) ^ (κ.k - 1) * f (ofComplex (p * z)) + (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) / p) / (√(p : ℝ) : ℂ) ^ (κ.k - 1)

structure IsEigenform : Prop where
  pos : 0 < N
  form : IsForm κ χ f
  ne : f ≠ 0
  eigen : ∀ p : ℕ, p.Prime → ¬p ∣ N → hecke κ χ f p = b p • f

end GeneralLinearForms.MainStatements₂.Classical2

namespace Quarter
-- Challenge 24892–24894.
noncomputable def maassHecke {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
    ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))
end Quarter

open FiniteCoverTheory.Statement (IsMaassEigenform)
open GeneralLinearForms.MainStatements₂.Classical2
open Quarter (maassHecke)
open Complex

-- Challenge 24930.
def cyclotomicIntegers (M : ℕ) : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {exp (2 * π * I / M)}

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- Exactly the first conjunct of DefinitionsAgree.eigenforms (24951),
universally quantified in its two arguments. -/
def EigenformsClause : Prop := ∀ (f : ℍ → ℂ) (a : ℕ → ℂ),
  ∀ μ, FiniteCoverTheory.Statement.IsMaassEigenform χ μ f a ↔ ∃ t : ℝ, μ = 1 / 4 + (t : ℂ) ^ 2 ∧ IsEigenform (.maass t) χ f a

-- Challenge 24969–24971.
def Eigenvalues : Prop := ∀ f, IsMaassForm χ (1 / 4) f → f ≠ 0 → ∃ M > 0,
  (∀ (p : ℕ) (c : ℂ), p.Prime → maassHecke χ p f = c • f → c ∈ cyclotomicIntegers M ∧ (p ∣ N → c = 0 ∨ c ^ M = 1)) ∧
  ∀ a : ℕ → ℂ, (∀ n > 0, maassHecke χ n f = a n • f) → ∀ n > 0, a n ∈ cyclotomicIntegers M

/-- Projection of Result.forms (25009). For each level and character the
two fields are obtained as (fun f a => (d.eigenforms f a).1) and u,
where (d,u) is the corresponding pair supplied by Result.forms. -/
def Forms : Prop := ∀ N > 0, ∀ χ : DirichletCharacter ℂ N, EigenformsClause χ ∧ Eigenvalues χ

/-- The two classical weight-zero presentations in the input have the
same fields. This independently checks DefinitionsAgree.alg (24943). -/
theorem alg (μ : ℂ) (f : ℍ → ℂ) :
    FiniteCoverTheory.Statement.IsMaassForm χ μ f ↔ IsMaassForm χ μ f := by
  constructor <;> intro h <;> exact ⟨h.smooth, h.laplace, h.modular, h.growth, h.cuspidal⟩

end Interface
