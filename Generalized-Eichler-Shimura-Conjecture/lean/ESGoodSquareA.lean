import ESSquareC
import ESPowerDimB
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K}

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Limits
section
variable {R S : Type} [CommRing R] [CommRing S]

private theorem schemeGI {X : Scheme} (f : X ⟶ Spec (.of R))
    [IsProper f] [Smooth f] [GeometricallyIntegral f] :
    GeometricallyIntegral (pullback.fst f f ≫ f) := by
  constructor
  intro L _ g Z i j pb
  have hpb := pb.of_bot' (.of_hasPullback f g)
  have : IsIntegral (pullback f g) :=
    GeometricallyIntegral.geometrically_isIntegral g _ _ (.of_hasPullback f g)
  have : IsLocallyNoetherian (pullback f g) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
  have aux {u : Z ⟶ pullback f g} (h : IsPullback i u (pullback.fst f f) (pullback.fst f g)) :
      IsIntegral Z := by
    have : GeometricallyIntegral u := MorphismProperty.of_isPullback h
      (inferInstance : GeometricallyIntegral (pullback.fst f f))
    have : Smooth u := MorphismProperty.of_isPullback h (inferInstance : Smooth (pullback.fst f f))
    exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian u
  exact aux hpb

def schemeSquare (B : AbelianScheme R) : AbelianScheme R where
  X := B.X ⊗ B.X
  grp := inferInstance
  isProper := by rw [Over.tensorObj_hom]; infer_instance
  smooth := by rw [Over.tensorObj_hom]; infer_instance
  geomIntegral := schemeGI B.X.hom

variable {f : R →+* S} {X : Over (Spec (.of R))} {Y : Over (Spec (.of S))}
    [GrpObj X] [GrpObj Y] {p : Y.left ⟶ X.left}

theorem square_basechange (h : IsBaseChange f X Y p) :
    ∃ q : (Y ⊗ Y).left ⟶ (X ⊗ X).left, IsBaseChange f (X ⊗ X) (Y ⊗ Y) q := by
  let q : (Y ⊗ Y).left ⟶ (X ⊗ X).left :=
    pullback.lift (pullback.fst Y.hom Y.hom ≫ p) (pullback.snd Y.hom Y.hom ≫ p)
      (by rw [Category.assoc, Category.assoc, h.isPullback.w, ← Category.assoc,
        ← Category.assoc, pullback.condition])
  have hf : q ≫ pullback.fst X.hom X.hom = pullback.fst Y.hom Y.hom ≫ p := pullback.lift_fst ..
  have hs : q ≫ pullback.snd X.hom X.hom = pullback.snd Y.hom Y.hom ≫ p := pullback.lift_snd ..
  refine ⟨q,?_,?_⟩
  · have sq := (IsPullback.of_hasPullback Y.hom Y.hom).flip.paste_horiz h.isPullback
    rw [← h.isPullback.w, ← hs] at sq
    exact (sq.of_right hf (.flip (.of_hasPullback X.hom X.hom))).paste_vert h.isPullback
  · intro T x y x' y' hx hy
    apply Over.tensorObj_ext
    · have t := h.mul T (x ≫ fst _ _) (y ≫ fst _ _) (x' ≫ fst _ _) (y' ≫ fst _ _)
        (by simp only [Over.comp_left, Over.fst_left, hx, Category.assoc, hf])
        (by simp only [Over.comp_left, Over.fst_left, hy, Category.assoc, hf])
      rw [← mul_comp, ← mul_comp] at t
      simpa only [Over.comp_left, Over.fst_left, Category.assoc, hf] using t
    · have t := h.mul T (x ≫ snd _ _) (y ≫ snd _ _) (x' ≫ snd _ _) (y' ≫ snd _ _)
        (by simp only [Over.comp_left, Over.snd_left, hx, Category.assoc, hs])
        (by simp only [Over.comp_left, Over.snd_left, hy, Category.assoc, hs])
      rw [← mul_comp, ← mul_comp] at t
      simpa only [Over.comp_left, Over.snd_left, Category.assoc, hs] using t
end
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.square_basechange