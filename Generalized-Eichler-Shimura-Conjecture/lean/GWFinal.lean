import ESWangChebotarev
import GWRootsB
import ESFiniteClasses
import ESVarietyExtension

/-! The local character extension theorem, with the exceptional factor
two, obtained via finite classes, Chebotarev and descent of powers. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace NumberFieldES.Wang
open NumberFieldES.GoodReduction
open CharactersWithLocalConditions (Fld)

theorem detect {k : Fld} [NumberField k] (S : Finset (Place k)) (n : ℕ) (hn : n ≠ 0) :
    DetectsPowers S n := by
  intro u h
  have hN : 0 < wangExponent n := by
    unfold wangExponent
    split <;> positivity
  exact descent u hn (fixed_root (S := S) u hN h)

/-- No character extension hypothesis is required. -/
theorem extension (K : Type) [Field K] [NumberField K] : GrunwaldWang K := by
  obtain ⟨k,nf,⟨e⟩⟩ := number_field_copy K
  exact wang_of_detection e detect
end NumberFieldES.Wang

namespace NumberFieldES.GoodReduction
open Module NumberField
open MainClauses.AbelianCuspForms (AbelianVariety)

variable {K : Type} [Field K] (B : AbelianVariety K)
variable [NumberField K] (A : InertiaData.{0,0} K)

theorem cyclic_for_variety {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput) :
    (∀ n ∈ GoodDegrees (GoodOver B), A.M₀ ∣ n) ∧
    (∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀))) ∧
    (¬ 8 ∣ A.M₀ → IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀) :=
  geometric_corollary5 B A H (all_base_changes B) models theory (NumberFieldES.Wang.extension K)

theorem cyclic_rational {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput)
    (hE : finrank ℚ E = 1) :
    A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀ :=
  geometric_corollary5_rational B A H (all_base_changes B) models theory hE (NumberFieldES.Wang.extension K)

end NumberFieldES.GoodReduction
#print axioms NumberFieldES.Wang.detect
#print axioms NumberFieldES.Wang.extension
#print axioms NumberFieldES.GoodReduction.cyclic_for_variety
#print axioms NumberFieldES.GoodReduction.cyclic_rational
