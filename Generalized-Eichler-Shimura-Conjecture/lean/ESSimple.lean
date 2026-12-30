import LieActionB
import ESGroupImage

/-!
# Cancellation for simple abelian varieties

An endomorphism has a closed subgroup image, which is proper and
geometrically integral. Simplicity forces this image to be the whole
variety unless the endomorphism is the constant identity section.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
namespace NumberFieldES.Lie

variable {K : Type} [Field K] {P : Pair K ℂ}

/-- A nontrivial endomorphism of a simple abelian variety is surjective. -/
theorem simple_surjective (f : EndZ P) (hf : f.val ≠ 1) : Surjective f.val.left := by
  let m := f.val.left
  have hcomp : IsProper (m ≫ P.A.X.hom) := by
    dsimp [m]
    rw [Over.w]
    infer_instance
  have hp : IsProper m := IsProper.of_comp m P.A.X.hom
  let B : Over (Spec (.of K)) := Over.mk (m.imageι ≫ P.A.X.hom)
  let i : B ⟶ P.A.X := Over.homMk m.imageι rfl
  let p : P.A.X ⟶ B := Over.homMk m.toImage (by
    change m.toImage ≫ m.imageι ≫ P.A.X.hom = P.A.X.hom
    rw [← Category.assoc, m.toImage_imageι]
    exact Over.w f.val)
  have hfac : p ≫ i = f.val := Over.OverMorphism.ext m.toImage_imageι
  have hclose : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion m.imageι)
  have hproperB : IsProper B.hom := by
    change IsProper (m.imageι ≫ P.A.X.hom)
    infer_instance
  have hqc : QuasiCompact p.left := inferInstanceAs (QuasiCompact m.toImage)
  have hsur : Surjective p.left := inferInstanceAs (Surjective m.toImage)
  have hsch : IsSchemeTheoreticallyDominant p.left := toImage_dominant m
  have hgcomp : GeometricallyIntegral (p.left ≫ B.hom) := by rw [Over.w]; infer_instance
  have hgi : GeometricallyIntegral B.hom := geometric_integrality p.left B.hom
  have hmon : IsMonHom (p ≫ i) := hfac.symm ▸ f.property
  obtain ⟨grpB, hmono⟩ := group_on_closed_image p i
  let B' : AbelianVariety K := { X := B, grp := grpB, isProper := hproperB, geomIntegral := hgi }
  have hs : i = 1 ∨ IsIso i := P.simple.2 B' i hmono hclose
  rcases hs with hz | hi
  · exact (hf (hfac.symm.trans (by rw [hz, comp_one]))).elim
  · have hii : IsIso i.left := (Over.forget _).map_isIso i
    rw [← hfac, Over.comp_left]
    infer_instance

/-- Cancellation in the endomorphism ring directly from the simplicity field
of the upstream pair. Here the map written as 1 is the trivial morphism. -/
theorem simple_cancellation (f g : EndZ P) (hf : f.val ≠ 1)
    (hfg : f.val ≫ g.val = 1) : g.val = 1 := by
  have hd := simple_surjective f hf
  have hint : AlgebraicGeometry.IsIntegral P.A.X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton P.A.X.hom
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated P.A.X.hom (by rw [Over.w, Over.w]) f.val.left
  rw [← Over.comp_left, ← Over.comp_left, hfg, comp_one]

end NumberFieldES.Lie

#print axioms NumberFieldES.Lie.simple_surjective
#print axioms NumberFieldES.Lie.simple_cancellation