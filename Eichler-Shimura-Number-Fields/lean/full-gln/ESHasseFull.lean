import ESHasseFinite
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HasseNormTheorem

/-! Full-library entry point. Build the HasseNormTheorem module in the gln
checkout at 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474 before checking this file.
The public statement export Challenge does not contain this theorem. -/
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace NumberFieldES.Hasse

theorem gln_norm : CyclicNormLaw := by
  intro E K _ _ _ _ _ _ b _ h re
  exact GeneralLinearForms.TwistedTrace.Has.exists_norm' (F := E) (K := K) (b := b) h re

theorem finite_ramification_from_gln {E D : Type}
    [Field E] [NumberField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    (hd : finrank E D = 4)
    (hn : ¬ ∃ r : D →+* Quaternion ℝ, Function.Injective r) :
    ∃ v : HeightOneSpectrum (𝓞 E),
      ¬Nonempty ((v.adicCompletion E ⊗[E] D) ≃ₐ[v.adicCompletion E] M (v.adicCompletion E)) :=
  finite_ramification gln_norm hd hn

end NumberFieldES.Hasse

#print axioms NumberFieldES.Hasse.gln_norm
#print axioms NumberFieldES.Hasse.finite_ramification_from_gln
