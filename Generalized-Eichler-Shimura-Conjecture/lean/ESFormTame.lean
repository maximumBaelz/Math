import ESTameBlock

/-!
# Exact exponent for the unitarily normalized gln form

The only gln-specific step here is specializing to `ptV` and
`FormExponent`. In the compact challenge statement the chosen place
`ptV` is defined using the upstream existence theorem `exists_over`.
The preceding module proves the calculation for every choice of prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace NumberFieldES.GoodReduction.GeometricPlace

open NumberField Module
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (WeilDeligneRep₂ ptV)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (FormExponent IsRec)
open AutomorphicTensorProduct (CF)

variable {E : Type} [Field E] [NumberField E]
    {k : Fld} [NumberField k] {A' : InertiaData.{0,0} k} {w : Place k}
    (D : GeometricPlace E A' w)

/-- The exponent in the level of the original form. -/
theorem form_tame_bad_two (hv : w ∈ A'.bad) (localTheory : D.BrauerInput)
    (hp : ¬ D.p - 1 ∣ 2 * finrank ℚ E) {π : CF k} (hrk : π.rk = 2)
    {a : ℕ} (V : WeilDeligneRep₂ (ptV k w).k (ptV k w).P ℂ 2)
    (hm : D.ParameterBlock (ptV k w) V) (hr : IsRec π w V) (ha : FormExponent π w a) :
    a = 2 := by
  have hh := ha.2
  rw [hrk] at hh
  exact D.tame_at_place hv localTheory hp (x := ptV k w) (ptV k w).ov V hm (hh V hr)

theorem form_large_prime_bad_two (hv : w ∈ A'.bad) (localTheory : D.BrauerInput)
    (hp : 2 * finrank ℚ E + 1 < D.p) {π : CF k} (hrk : π.rk = 2)
    {a : ℕ} (V : WeilDeligneRep₂ (ptV k w).k (ptV k w).P ℂ 2)
    (hm : D.ParameterBlock (ptV k w) V) (hr : IsRec π w V) (ha : FormExponent π w a) :
    a = 2 := by
  have hh := ha.2
  rw [hrk] at hh
  exact D.large_prime_at_place hv localTheory hp (x := ptV k w) (ptV k w).ov V hm (hh V hr)

end NumberFieldES.GoodReduction.GeometricPlace

#print axioms WeilDeligneTheory.ptV
#print axioms NumberFieldES.GoodReduction.GeometricPlace.form_tame_bad_two
#print axioms NumberFieldES.GoodReduction.GeometricPlace.form_large_prime_bad_two