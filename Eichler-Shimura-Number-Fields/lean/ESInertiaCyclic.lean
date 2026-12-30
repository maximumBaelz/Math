import ESWild02
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cyclic inertia from a faithful determinant-one block

The common kernel identifies the finite quotient with the matrix image.
-/
namespace NumberFieldES.GoodReduction

open Matrix

theorem cyclic_on_block {A Γ F : Type} [Group A] [Group Γ] [Finite Γ]
    [Field F] [IsAlgClosed F] [CharZero F]
    (T : A →* Γ) (onto : Function.Surjective T) (ρ : A →* GL (Fin 2) F)
    (hk : ∀ g : A, T g = 1 ↔ ρ g = 1)
    (hd : ∀ g : A, (ρ g).val.det = 1)
    (hc : ∀ g s : A, Commute (ρ g) (ρ s)) : IsCyclic Γ := by
  classical
  choose s hs using onto
  have eqv (x y : A) : T x = T y ↔ ρ x = ρ y := by
    simpa only [map_mul, map_inv, inv_mul_eq_one] using hk (x⁻¹ * y)
  let R : Γ →* Matrix (Fin 2) (Fin 2) F :=
    { toFun := fun x => (ρ (s x)).val
      map_one' := by rw [(hk _).mp (hs 1)]; rfl
      map_mul' := by
        intro x y
        have h : ρ (s (x*y)) = ρ (s x * s y) := (eqv _ _).mp (by rw [map_mul,hs,hs,hs])
        rw [h,map_mul]
        rfl }
  have inj : Function.Injective R := by
    intro x y h
    have e : ρ (s x) = ρ (s y) := Units.ext h
    exact (hs x).symm.trans (((eqv _ _).mpr e).trans (hs y))
  apply ESWild.cyclic_of_commuting R inj (fun x => hd (s x))
  intro x y
  apply inj
  rw [map_mul,map_mul]
  exact congrArg Units.val (hc (s x) (s y)).eq

end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.cyclic_on_block