import ESHasseFinite

/-! Signature check for the cyclic norm input. The original three names
in gln are SteinbergForms.Hasse.IsNorm, SteinbergForms.Hasse.IsNormAt and
GeneralLinearForms.TwistedTrace.Has.exists_norm'.  The theorem is an explicit
argument below.  The two definitions here live in a separate namespace. -/
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace NumberFieldES.Hasse.GlnCheck

abbrev Place (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)

section Norm
variable {F K R : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [CommRing R] [Algebra F R]
variable (K R) in
def IsNorm (b : F) : Prop := ∃ t : R ⊗[F] K, Algebra.norm R t = algebraMap F R b
end Norm

section LocalNorm
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable (K) in
abbrev IsNormAt (v : Place F) (b : F) : Prop := IsNorm K (v.adicCompletion F) b
end LocalNorm

theorem from_statement (exists_norm' : ∀ {F K : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsGalois F K] {b : F}
    [IsCyclic Gal(K/F)] (_ : ∀ v, IsNormAt K v b)
    (_ : ∀ φ : F →+* ℝ, ∃ x, x ^ finrank F K = φ b), ∃ x : K, Algebra.norm F x = b) :
    CyclicNormLaw := by
  intro E K _ _ _ _ _ _ b _ h re
  exact exists_norm' (F := E) (K := K) (b := b) h re

end NumberFieldES.Hasse.GlnCheck

#print axioms NumberFieldES.Hasse.GlnCheck.from_statement
#print axioms NumberFieldES.Hasse.finite_ramification
