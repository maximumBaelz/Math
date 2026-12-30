import LieDownA
import LieRationalC
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open Module
open scoped Classical TensorProduct
namespace NumberFieldES.Lie

variable {K : Type} [Field K] {P : Pair K ℂ} {τ : K →+* ℂ} {d : ℕ}
    (F : Frame P τ d) (L : Subfield ℂ)
    [Algebra P.E L] [IsScalarTower P.E L ℂ]

namespace Frame

/-- The integral action restricts to every invariant L-subspace. -/
def restrict (W : Submodule L (Fin d → ℂ))
    (h : ∀ f : EndZ P, ∀ w ∈ W, F.action f w ∈ W) :
    IntegralAction P (Module.End L W) where
  act f := ((F.action f).restrictScalars L).restrict (h f)
  one f e := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (F.action_one f e) x.val
  add f g u e := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (F.action_add f g u e) x.val
  mul f g u e := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (F.action_mul f g u e) x.val
  ctr e := by
    rw [IsScalarTower.algebraMap_apply P.E L (Module.End L W)]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change F.action ⟨e.val, e.property.1⟩ x.val =
      ((algebraMap P.E L (P.toImageField e) : L) : ℂ) • x.val
    have eq : ((algebraMap P.E L (P.toImageField e) : L) : ℂ) = P.φ e :=
      (IsScalarTower.algebraMap_apply P.E L ℂ (P.toImageField e)).symm
    rw [eq, F.action_centre]
    rfl

omit [Algebra P.E L] [IsScalarTower P.E L ℂ] in
include F in
theorem descend (hK : ∀ a, τ a ∈ L) (hE : P.E ≤ L) (hd : 0 < d) :
    ∃ W : Submodule L (Fin d → ℂ), Nontrivial W ∧ FiniteDimensional L W ∧
      finrank L W ≤ d ∧ ∀ f : EndZ P, ∀ w ∈ W, F.action f w ∈ W := by
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one L (one_ne_zero : (1 : ℂ) ≠ 0)
  let t := F.T L hK hE (project L p)
  obtain ⟨hf, hu⟩ := small_image L p hp t (F.idempotent L hK hE p)
  refine ⟨LinearMap.range t, F.proj_ne L hK hE p hp hd, hf, ?_, ?_⟩
  · simpa using hu
  · rintro f _ ⟨x, rfl⟩
    exact ⟨F.action f x, F.commute_T _ _ _ _ _ _⟩

end Frame
variable {D : Type} [DivisionRing D] [Algebra P.E D] [CharZero D]
  [NumberField P.E] [FiniteDimensional P.E L] (R : RationalModel P D)

include R in
/-- For every common field of definition inside C, the base change of
the rational endomorphism algebra is a matrix algebra of index size. -/
theorem split_at (hK : ∀ a, τ a ∈ L) (hd : 0 < d) (hi : P.Index d)
    (h : P.LieDim τ d) :
    Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin d) (Fin d) L) := by
  obtain ⟨F⟩ := frame_iff.mp h
  have hE : P.E ≤ L := by
    intro x hx
    let y : P.E := ⟨x, hx⟩
    have he : (algebraMap P.E L y : ℂ) = x := (IsScalarTower.algebraMap_apply P.E L ℂ y).symm
    exact he ▸ (algebraMap P.E L y).property
  obtain ⟨W, nt, ft, hu, hw⟩ := F.descend L hK hE hd
  letI : Algebra.IsCentral P.E D := R.central
  obtain ⟨ρ, _⟩ := IntegralAction.rational R (F.restrict L W hw) hi
  obtain ⟨hdim, ⟨u⟩⟩ := split hd (R.relative_rank hi) hu ρ
  exact ⟨u.trans (LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq L W hdim))⟩
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.split_at