import ESPeriods
import ESTatePoints
/-! The action on periods follows from the existence of additive lifts.
No compatibility between the chosen lifts is required. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix Module CategoryTheory AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms
open CharactersWithLocalConditions (Fld Qb)
open scoped Classical TensorProduct
namespace NumberFieldES.Uniformization

namespace Cover
variable {A U : Type} [Group A] [AddCommGroup U] {r ℓ : ℕ}
    (C : Cover A U r ℓ) [Fact ℓ.Prime]
    {K : Type} [Field K] {P : Pair K ℂ}

/-- A lift of every integral endomorphism descends to a unital action
on the period lattice. Both ring laws are consequences of uniqueness. -/
theorem period_action (e : A →* Points P.A) (he : Function.Injective e)
    (lifts : ∀ f : Lie.EndZ P, ∃ F : Module.End ℤ U,
      ∀ x, e (C.π (F x)) = e (C.π x) ≫ f.val) :
    Nonempty (Lie.RawAction P (Module.End ℤ (Fin r → ℤ))) := by
  choose F hF using lifts
  have stability (f : Lie.EndZ P) (z : Fin r → ℤ) :
      ∃ t, C.periods t = F f (C.periods z) := by
    apply (C.exact _).mp
    apply he
    rw [hF, (C.exact _).mpr ⟨z,rfl⟩, map_one]
    have : IsMonHom f.val := f.property
    rw [one_comp]
  choose t ht using stability
  let act (f : Lie.EndZ P) : Module.End ℤ (Fin r → ℤ) :=
    AddMonoidHom.toIntLinearMap {
      toFun := t f
      map_zero' := by
        apply C.inj
        rw [ht, map_zero, map_zero]
      map_add' := by
        intro x y
        apply C.inj
        rw [ht, map_add, map_add, map_add, ht, ht] }
  have happ (f : Lie.EndZ P) (z : Fin r → ℤ) :
      C.periods (act f z) = F f (C.periods z) := ht f z
  refine ⟨⟨act, ?_, ?_, ?_⟩⟩
  · intro f hf
    have h1 : F f = 1 := by
      apply C.lift_ext
      intro x
      apply he
      rw [hF, hf, Category.comp_id]
      rfl
    apply LinearMap.ext
    intro z
    apply C.inj
    rw [happ,h1]
    rfl
  · intro f g u hu
    have ha : F u = F f + F g := by
      apply C.lift_ext
      intro x
      apply he
      rw [hF, hu, comp_mul, LinearMap.add_apply, C.add, map_mul, hF, hF]
    apply LinearMap.ext
    intro z
    apply C.inj
    rw [happ, ha, LinearMap.add_apply, LinearMap.add_apply, map_add, happ, happ]
  · intro f g u hu
    have hm : F u = F f * F g := by
      apply C.lift_ext
      intro x
      apply he
      change e (C.π (F u x)) = e (C.π (F f (F g x)))
      rw [hF, hu, hF, hF, Category.assoc]
    apply LinearMap.ext
    intro z
    apply C.inj
    change C.periods (act u z) = C.periods (act f (act g z))
    rw [happ, hm, happ, happ]
    rfl

end Cover
end NumberFieldES.Uniformization
#print axioms NumberFieldES.Uniformization.Cover.period_action
