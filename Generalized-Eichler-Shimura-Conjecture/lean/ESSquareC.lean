import LiePowerC
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K}

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
section
open CategoryTheory.Limits
private theorem intPull {X Y Z S : Scheme} {u : Z ⟶ X} {v : Z ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S}
    [GeometricallyIntegral f] [Flat f] [UniversallyOpen f] [IsIntegral Y] [IsLocallyNoetherian Y]
    (pb : IsPullback u v f g) : IsIntegral Z := by
  have : GeometricallyIntegral v := MorphismProperty.of_isPullback pb
    (inferInstance : GeometricallyIntegral f)
  have : Flat v := MorphismProperty.of_isPullback pb (inferInstance : Flat f)
  have : UniversallyOpen v := MorphismProperty.of_isPullback pb (inferInstance : UniversallyOpen f)
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian v

theorem gi_square {X : Scheme} (f : X ⟶ Spec (.of K))
    [IsProper f] [GeometricallyIntegral f] :
    GeometricallyIntegral (pullback.fst f f ≫ f) := by
  constructor
  intro L _ g Z i j pb
  have : IsIntegral (pullback f g) :=
    GeometricallyIntegral.geometrically_isIntegral g _ _ (.of_hasPullback f g)
  exact intPull (pb.of_bot' (.of_hasPullback f g))
end

def square (B : AbelianVariety K) : AbelianVariety K where
  X := B.X ⊗ B.X
  grp := inferInstance
  isProper := by rw [Over.tensorObj_hom]; infer_instance
  geomIntegral := gi_square B.X.hom

def singlePower (P : Pair K ℂ) : Power P P.A 1 where
  inc _ := 𝟙 _
  pr _ := 𝟙 _
  mon_inc _ := by infer_instance
  mon_pr _ := by infer_instance
  diag _ := by simp
  off i j h := (h (Subsingleton.elim _ _)).elim
  joint a b h := by simpa using h 0

def squarePower (P : Pair K ℂ) : Power P (square P.A) 2 where
  inc := ![lift (𝟙 P.A.X) (1 : P.A.X ⟶ P.A.X), lift (1 : P.A.X ⟶ P.A.X) (𝟙 P.A.X)]
  pr := ![fst P.A.X P.A.X, snd P.A.X P.A.X]
  mon_inc i := by
    have : IsMonHom (1 : P.A.X ⟶ P.A.X) := (0 : Mon.mk P.A.X ⟶ Mon.mk P.A.X).isMonHom_hom
    fin_cases i
    · exact (inferInstance : IsMonHom (lift (𝟙 P.A.X) (1 : P.A.X ⟶ P.A.X)))
    · exact (inferInstance : IsMonHom (lift (1 : P.A.X ⟶ P.A.X) (𝟙 P.A.X)))
  mon_pr i := by
    fin_cases i
    · exact (inferInstance : IsMonHom (fst P.A.X P.A.X))
    · exact (inferInstance : IsMonHom (snd P.A.X P.A.X))
  diag i := by fin_cases i <;> simp [square]
  off i j h := by fin_cases i <;> fin_cases j <;> simp_all [square]
  joint a b h := by
    apply CartesianMonoidalCategory.hom_ext
    · exact h 0
    · exact h 1
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.squarePower