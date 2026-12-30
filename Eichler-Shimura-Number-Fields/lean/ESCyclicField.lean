import Mathlib

/-!
# Realizing cyclic quotients by field extensions

Use infinite Galois theory to pass from a quotient of the absolute Galois
group with open kernel to a finite extension inside the algebraic closure.
This applies to both local and global fields of characteristic zero.
-/

set_option autoImplicit false
noncomputable section

namespace NumberFieldES.GoodReduction

open Module

abbrev AbsGal (K : Type*) [Field K] := Gal(AlgebraicClosure K/K)
abbrev Extension (K : Type*) [Field K] := IntermediateField K (AlgebraicClosure K)

/-- A finite cyclic extension inside the chosen algebraic closure. -/
def CyclicField {K : Type*} [Field K] (L : Extension K) : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧ IsCyclic Gal(L/K)

/-- The fixed field of the kernel realizes the given quotient, preserving
the Galois group, its order and the precise subgroup fixing the field. -/
theorem cyclic_field_of_quotient {K Γ : Type*} [Field K] [CharZero K]
    [Group Γ] [IsCyclic Γ] (R : AbsGal K →* Γ)
    (hopen : IsOpen (R.ker : Set (AbsGal K))) (hs : Function.Surjective R) :
    ∃ L : Extension K, CyclicField L ∧ L.fixingSubgroup = R.ker ∧
      Nonempty (Gal(L/K) ≃* Γ) ∧ finrank K L = Nat.card Γ := by
  let H : ClosedSubgroup (AbsGal K) := ⟨R.ker, R.ker.isClosed_of_isOpen hopen⟩
  let L : Extension K := IntermediateField.fixedField H.toSubgroup
  have hfix : L.fixingSubgroup = R.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hnormal : H.toSubgroup.Normal := MonoidHom.normal_ker R
  have hfd : FiniteDimensional K L := by
    apply (InfiniteGalois.isOpen_iff_finite L).mp
    rw [hfix]
    exact hopen
  have hgal : IsGalois K L := by
    apply (InfiniteGalois.normal_iff_isGalois L).mp
    rw [hfix]
    exact hnormal
  let e : Gal(L/K) ≃* Γ := (InfiniteGalois.normalAutEquivQuotient H).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective R hs)
  refine ⟨L, ⟨hfd, hgal, e.isCyclic.mpr inferInstance⟩, hfix, ⟨e⟩, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv]

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.cyclic_field_of_quotient
