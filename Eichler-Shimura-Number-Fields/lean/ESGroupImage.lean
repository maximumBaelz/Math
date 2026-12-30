import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Scheme-theoretic images of homomorphisms

We descend the group structure from a group over a field to the image of an
endomorphism. The factorization for multiplication uses schematic dominance
of the product map. Its target is reduced by geometric integrality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open CategoryTheory.Limits
namespace NumberFieldES.Lie

section GroupStructure

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {B A : C} [GrpObj A]

/-- The group structure descends along a monomorphism whose image is
closed under the three operations on generalized points. -/
theorem subgroup_structure (i : B ⟶ A) [Mono i]
    (e : 𝟙_ C ⟶ B) (he : e ≫ i = 1)
    (m : B ⊗ B ⟶ B) (hm : m ≫ i = (fst B B ≫ i) * (snd B B ≫ i))
    (v : B ⟶ B) (hv : v ≫ i = i⁻¹) :
    ∃ _ : GrpObj B, IsMonHom i := by
  let grp : GrpObj B := {
    one := e
    mul := m
    inv := v
    one_mul := by
      rw [← cancel_mono i, Category.assoc, hm, comp_mul]
      simp [he, leftUnitor_hom]
    mul_one := by
      rw [← cancel_mono i, Category.assoc, hm, comp_mul]
      simp [he, rightUnitor_hom]
    mul_assoc := by
      rw [← cancel_mono i, Category.assoc, hm, Category.assoc, Category.assoc, hm]
      simp [comp_mul, hm, _root_.mul_assoc]
    left_inv := by
      rw [← cancel_mono i, Category.assoc, hm, comp_mul, Category.assoc, he]
      simp [hv]
    right_inv := by
      rw [← cancel_mono i, Category.assoc, hm, comp_mul, Category.assoc, he]
      simp [hv] }
  refine ⟨grp, ?_, ?_⟩
  · exact he.trans (one_eq_one A).symm
  · change m ≫ i = _
    rw [hm, mul_eq_mul, comp_mul, tensorHom_fst, tensorHom_snd]

end GroupStructure

section Image

variable {K : Type} [Field K]

/-- Quasi-compact maps are schematically dominant onto their scheme-theoretic
image. On an affine chart this is injectivity after dividing by the kernel. -/
theorem toImage_dominant {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens => ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩)
    (f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y))
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (f.toImage_app_injective U)

/-- Descent of geometric integrality along a quasi-compact, surjective,
schematically dominant morphism over a field. -/
theorem geometric_integrality {X Y : Scheme.{0}} (p : X ⟶ Y) (s : Y ⟶ Spec (.of K))
    [GeometricallyIntegral (p ≫ s)] [QuasiCompact p] [Surjective p]
    [IsSchemeTheoreticallyDominant p] : GeometricallyIntegral s := by
  constructor
  intro k _ z Z u v hu
  have hpb := (IsPullback.of_hasPullback p u).paste_vert hu
  have hint : AlgebraicGeometry.IsIntegral (pullback p u) :=
    GeometricallyIntegral.geometrically_isIntegral z _ _ hpb
  have hflat : Flat u := MorphismProperty.of_isPullback hu.flip (inferInstance : Flat z)
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨(pullback.snd p u).surjective.irreducibleSpace (pullback.snd p u).continuous,
    IsSchemeTheoreticallyDominant.isReduced (pullback.snd p u)⟩

variable {S : Scheme.{0}} {A B X Y : Over S}

/-- Factoring through a closed subscheme may be checked on a
schematically dominant test map. -/
theorem descend_factor (i : B ⟶ A) [IsClosedImmersion i.left]
    (g : Y ⟶ A) (p : X ⟶ Y) [IsSchemeTheoreticallyDominant p.left]
    (k : X ⟶ B) (h : p ≫ g = k ≫ i) : ∃ l : Y ⟶ B, l ≫ i = g := by
  have he : p.left ≫ g.left = k.left ≫ i.left := by
    rw [← Over.comp_left, h, Over.comp_left]
  have hker : i.left.ker ≤ g.left.ker := by
    have hl := k.left.le_ker_comp i.left
    rwa [← he, Scheme.Hom.ker_comp, p.left.ker_eq_bot, Scheme.IdealSheafData.map_bot] at hl
  let l := IsClosedImmersion.lift i.left g.left hker
  have hl : l ≫ i.left = g.left := IsClosedImmersion.lift_fac _ _ _
  have hw : l ≫ B.hom = Y.hom := by
    rw [← Over.w i, ← Category.assoc, hl, Over.w]
  exact ⟨Over.homMk l hw, Over.OverMorphism.ext hl⟩

/-- A product of two copies of a surjection is surjective over the base.
The pointwise assertion uses the carrier of the scheme fibre product. -/
theorem square_surjective (p : A ⟶ B) [Surjective p.left] :
    Surjective (p ⊗ₘ p).left := by
  constructor
  have h := Scheme.Pullback.range_map A.hom A.hom B.hom B.hom p.left p.left (𝟙 S)
    (by simp) (by simp)
  rw [Set.range_eq_univ.mpr p.left.surjective] at h
  apply Set.range_eq_univ.mp
  exact h.trans (by simp)

/-- If the target of a surjection is geometrically integral, both group
multiplication and inversion factor on its scheme image. -/
theorem group_on_closed_image {A B : Over (Spec (.of K))} [GrpObj A]
    [GeometricallyIntegral B.hom] [IsProper B.hom] (p : A ⟶ B) (i : B ⟶ A)
    [Surjective p.left] [IsSchemeTheoreticallyDominant p.left] [IsClosedImmersion i.left]
    [IsMonHom (p ≫ i)] : ∃ _ : GrpObj B, IsMonHom i := by
  have hm : Mono i := Over.mono_of_mono_left i
  have hi : AlgebraicGeometry.IsIntegral B.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  have hnoeth : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have hprod : AlgebraicGeometry.IsIntegral (B ⊗ B).left := by
    dsimp
    infer_instance
  have hsur := square_surjective p
  have hdom : IsSchemeTheoreticallyDominant (p ⊗ₘ p).left :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  obtain ⟨m, hm⟩ := descend_factor i ((fst B B ≫ i) * (snd B B ≫ i)) (p ⊗ₘ p)
    ((fst A A * snd A A) ≫ p) (by
      rw [Category.assoc, mul_comp, comp_mul, tensorHom_fst_assoc, tensorHom_snd_assoc])
  obtain ⟨v, hv⟩ := descend_factor i (i⁻¹) p ((𝟙 A)⁻¹ ≫ p) (by
    rw [Category.assoc, GrpObj.inv_comp, GrpObj.comp_inv, Category.id_comp])
  apply subgroup_structure i ((1 : 𝟙_ _ ⟶ A) ≫ p) _ m hm v hv
  rw [Category.assoc, one_comp]

end Image
end NumberFieldES.Lie

#print axioms NumberFieldES.Lie.group_on_closed_image
#print axioms NumberFieldES.Lie.geometric_integrality
#print axioms NumberFieldES.Lie.toImage_dominant