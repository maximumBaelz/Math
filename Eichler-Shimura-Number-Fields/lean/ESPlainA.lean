import ESPowerModelsB
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K}

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Limits
open ReciprocityAllWeights.EtaleCohomologyOfVarieties

/-- Base change of a relative square without group hypotheses. -/
theorem plain_square {S T : Scheme} {f : T ⟶ S} {X : Over S} {Y : Over T}
    {p : Y.left ⟶ X.left} (h : IsPullback p Y.hom X.hom f) :
    ∃ q : (Y ⊗ Y).left ⟶ (X ⊗ X).left, IsPullback q (Y ⊗ Y).hom (X ⊗ X).hom f := by
  let q : (Y ⊗ Y).left ⟶ (X ⊗ X).left :=
    pullback.lift (pullback.fst Y.hom Y.hom ≫ p) (pullback.snd Y.hom Y.hom ≫ p)
      (by rw [Category.assoc, Category.assoc, h.w, ← Category.assoc,
        ← Category.assoc, pullback.condition])
  have hf : q ≫ pullback.fst X.hom X.hom = pullback.fst Y.hom Y.hom ≫ p := pullback.lift_fst ..
  have hs : q ≫ pullback.snd X.hom X.hom = pullback.snd Y.hom Y.hom ≫ p := pullback.lift_snd ..
  refine ⟨q,?_⟩
  · have sq := (IsPullback.of_hasPullback Y.hom Y.hom).flip.paste_horiz h
    rw [← h.w, ← hs] at sq
    exact (sq.of_right hf (.flip (.of_hasPullback X.hom X.hom))).paste_vert h

def pointEquiv {R L : Type} [CommRing R] [Field L] {U : Scheme}
    (f : U ⟶ Spec (.of R)) (φ : R →+* L) :
    Points f φ ≃ (Over.mk (Spec.map (CommRingCat.ofHom φ)) ⟶ Over.mk f) where
  toFun x := Over.homMk x.val x.property
  invFun x := ⟨x.left, Over.w x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- This version also accepts a smooth projective model with no chosen group law. -/
def PlainModels (P : Pair K ℂ) (A : AbelianVariety K) (r : ℕ) : Prop :=
  ∀ (S : Scheme) (f : Spec (.of K) ⟶ S) (B : Over S) (p : P.A.X.left ⟶ B.left),
    IsPullback p P.A.X.hom B.hom f →
      ∃ (Y : Over S) (q : A.X.left ⟶ Y.left), IsPullback q A.X.hom Y.hom f ∧
        (Smooth B.hom → Smooth Y.hom) ∧ (IsProper B.hom → IsProper Y.hom) ∧
        ∀ (T : Over S), Nonempty ((T ⟶ Y) ≃ (Fin r → (T ⟶ B)))

theorem plain_one (P : Pair K ℂ) : PlainModels P P.A 1 := by
  intro R f B p hp
  refine ⟨B, p, hp, id, id, fun T => ⟨?_⟩⟩
  exact { toFun := fun x _ => x
          invFun := fun c => c 0
          left_inv := fun _ => rfl
          right_inv := fun c => by funext i; exact congrArg c (Subsingleton.elim _ _) }

theorem plain_two (P : Pair K ℂ) : PlainModels P (square P.A) 2 := by
  intro R f B p hp
  obtain ⟨q,hq⟩ := plain_square (X := B) (Y := P.A.X) hp
  refine ⟨B ⊗ B, q, hq, ?_, ?_, fun T => ⟨?_⟩⟩
  · intro h
    rw [Over.tensorObj_hom]
    infer_instance
  · intro h
    rw [Over.tensorObj_hom]
    infer_instance
  refine {
    toFun := fun x => ![x ≫ fst _ _, x ≫ snd _ _]
    invFun := fun c => lift (c 0) (c 1)
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · intro c
    funext i
    fin_cases i <;> simp

theorem full_power {d : ℕ} (hd : d = 1 ∨ d = 2) (P : Pair K ℂ) :
    ∃ A : AbelianVariety K, Nonempty (Power P A (2/d)) ∧
      PowerModels P A (2/d) ∧ PlainModels P A (2/d) := by
  rcases hd with rfl | rfl
  · exact ⟨square P.A, ⟨squarePower P⟩, square_models P, plain_two P⟩
  · exact ⟨P.A, ⟨singlePower P⟩, one_models P, plain_one P⟩

theorem PlainModels.count {R L : Type} [CommRing R] [Field L] {r : ℕ}
    (h : PlainModels P A r) {U : Scheme}
    (j : R →+* K) (f : U ⟶ Spec (.of R)) (p : P.A.X.left ⟶ U)
    (hp : IsPullback p P.A.X.hom f (Spec.map (CommRingCat.ofHom j))) (φ : R →+* L) :
    ∃ (Y : Over (Spec (.of R))) (q : A.X.left ⟶ Y.left),
      IsPullback q A.X.hom Y.hom (Spec.map (CommRingCat.ofHom j)) ∧
      (Smooth f → Smooth Y.hom) ∧ (IsProper f → IsProper Y.hom) ∧
      Nonempty (Points Y.hom φ ≃ (Fin r → Points f φ)) := by
  obtain ⟨Y,q,hq,hs,hpr,he⟩ := h _ _ (Over.mk f) p hp
  obtain ⟨e⟩ := he (Over.mk (Spec.map (CommRingCat.ofHom φ)))
  exact ⟨Y,q,hq,hs,hpr,⟨(pointEquiv Y.hom φ).trans
    (e.trans (Equiv.arrowCongr (Equiv.refl _) (pointEquiv f φ).symm))⟩⟩
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.full_power
#print axioms NumberFieldES.Lie.PlainModels.count