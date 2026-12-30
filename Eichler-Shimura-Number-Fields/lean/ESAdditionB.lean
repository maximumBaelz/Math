import ESVarietyExtension
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace NumberFieldES.Cohomology
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField
open MainClauses.AbelianCuspForms (AbelianVariety)
open CharactersWithLocalConditions (Qb Fld)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsVariety)
open UnitarySimilitudeShimura (bc spectrumMap₂)
open scoped CategoryTheory.Obj

/-- The square and both unit sections used in the cohomological argument. -/
structure Addition {S X : Scheme.{0}} (f : X ⟶ S) where
  Y : Scheme.{0}
  p : Y ⟶ X
  q : Y ⟶ X
  m : Y ⟶ X
  e : S ⟶ X
  l : X ⟶ Y
  r : X ⟶ Y
  pb : IsPullback p q f f
  lp : l ≫ p = 𝟙 X
  rq : r ≫ q = 𝟙 X
  rp : r ≫ p = f ≫ e
  lq : l ≫ q = f ≫ e
  lm : l ≫ m = 𝟙 X
  rm : r ≫ m = 𝟙 X

def ofGroup {S : Scheme.{0}} (A : Over S) [GrpObj A] : Addition A.hom := by
  let Y := pullback A.hom A.hom
  let p : Y ⟶ A.left := pullback.fst _ _
  let q : Y ⟶ A.left := pullback.snd _ _
  have sq : p ≫ A.hom = q ≫ A.hom := pullback.condition
  let W := Over.mk (p ≫ A.hom)
  let P : W ⟶ A := Over.homMk p rfl
  let Q : W ⟶ A := Over.homMk q sq.symm
  let L : A.left ⟶ Y := pullback.lift (𝟙 _) (1 : A ⟶ A).left (by simp)
  let R : A.left ⟶ Y := pullback.lift (1 : A ⟶ A).left (𝟙 _) (by simp)
  have lp : L ≫ p = 𝟙 A.left := pullback.lift_fst _ _ _
  have lq : L ≫ q = (1 : A ⟶ A).left := pullback.lift_snd _ _ _
  have rp : R ≫ p = (1 : A ⟶ A).left := pullback.lift_fst _ _ _
  have rq : R ≫ q = 𝟙 A.left := pullback.lift_snd _ _ _
  let u : A ⟶ W := Over.homMk L (by change L ≫ p ≫ A.hom = A.hom; rw [← Category.assoc,lp,Category.id_comp])
  let z : A ⟶ W := Over.homMk R (by change R ≫ p ≫ A.hom = A.hom; rw [sq,← Category.assoc,rq,Category.id_comp])
  have unit : (1 : A ⟶ A).left = A.hom ≫ (1 : Over.mk (𝟙 S) ⟶ A).left := by
    let a : A ⟶ Over.mk (𝟙 S) := Over.homMk A.hom (by simp)
    exact congrArg Over.Hom.left (show (1 : A ⟶ A) = a ≫ 1 by simp)
  refine ⟨Y,p,q,(P*Q).left,(1 : Over.mk (𝟙 S) ⟶ A).left,L,R,
    IsPullback.of_hasPullback _ _,lp,rq,rp.trans unit,lq.trans unit,?_,?_⟩
  · have h : u ≫ (P * Q) = 𝟙 A := by
      have hu : u ≫ P = 𝟙 A := Over.OverMorphism.ext lp
      have hu' : u ≫ Q = 1 := Over.OverMorphism.ext lq
      rw [comp_mul,hu,hu',_root_.mul_one]
    exact congrArg Over.Hom.left h
  · have h : z ≫ (P * Q) = 𝟙 A := by
      have hz : z ≫ P = 1 := Over.OverMorphism.ext rp
      have hz' : z ≫ Q = 𝟙 A := Over.OverMorphism.ext rq
      rw [comp_mul,hz,hz',_root_.one_mul]
    exact congrArg Over.Hom.left h

variable {k : Fld} (B : AbelianVariety k)

abbrev fibreMap : bc B.X.hom (algebraMap k Qb) ⟶ Spec (.of Qb) :=
  pullback.snd B.X.hom (spectrumMap₂ (algebraMap k Qb))

def addition : Addition (fibreMap B) :=
  ofGroup ((Over.pullback (spectrumMap₂ (algebraMap k Qb))).obj B.X)

theorem integral : IsIntegral (bc B.X.hom (algebraMap k Qb)) :=
  GeometricallyIntegral.isIntegral_of_subsingleton (fibreMap B)

theorem variety {d : ℕ} (h : IsVariety d B.X.hom) : IsVariety d (fibreMap B) :=
  Results.hasse_weil_smooth_proper.2.2.2.2 k _ B.X.hom d h

end NumberFieldES.Cohomology
#print axioms NumberFieldES.Cohomology.addition
#print axioms NumberFieldES.Cohomology.integral
#print axioms NumberFieldES.Cohomology.variety
