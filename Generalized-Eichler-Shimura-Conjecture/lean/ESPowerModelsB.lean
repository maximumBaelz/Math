import ESGoodSquareA
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K}

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open NumberField

/-- The power of a smooth proper model over the valuation ring, simultaneously
a product on every test object and a model of the specified generic fibre. -/
def PowerModels (P : Pair K ℂ) (A : AbelianVariety K) (r : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] (f : R →+* K) (B : AbelianScheme R)
    (p : P.A.X.left ⟶ B.X.left), IsBaseChange f B.X P.A.X p →
      ∃ (Y : AbelianScheme R) (q : A.X.left ⟶ Y.X.left), IsBaseChange f Y.X A.X q ∧
        ∀ (T : Over (Spec (.of R))), Nonempty ((T ⟶ Y.X) ≃ (Fin r → (T ⟶ B.X)))

theorem one_models (P : Pair K ℂ) : PowerModels P P.A 1 := by
  intro R _ f B p hp
  refine ⟨B, p, hp, fun T => ⟨?_⟩⟩
  exact { toFun := fun x _ => x
          invFun := fun c => c 0
          left_inv := fun _ => rfl
          right_inv := fun c => by funext i; exact congrArg c (Subsingleton.elim _ _) }

theorem square_models (P : Pair K ℂ) : PowerModels P (square P.A) 2 := by
  intro R _ f B p hp
  obtain ⟨q,hq⟩ := square_basechange hp
  refine ⟨schemeSquare B, q, hq, fun T => ⟨?_⟩⟩
  change (T ⟶ B.X ⊗ B.X) ≃ (Fin 2 → (T ⟶ B.X))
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

theorem exists_power [NumberField K] {d : ℕ} (facts : CitedAbelianVarietyFacts)
    (hd : d = 1 ∨ d = 2) (idx : P.Index d)
    (hg : topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ)) :
    ∃ A : AbelianVariety K, Nonempty (Power P A (2/d)) ∧
      topologicalKrullDim A.X.left = (2 * Module.finrank ℚ P.E : ℕ) ∧
      PowerModels P A (2/d) := by
  have ex : ∃ Y : AbelianVariety K, Nonempty (Power P Y (2/d)) ∧ PowerModels P Y (2/d) := by
    rcases hd with rfl | rfl
    · exact ⟨square P.A, ⟨squarePower P⟩, square_models P⟩
    · exact ⟨P.A, ⟨singlePower P⟩, one_models P⟩
  obtain ⟨Y,⟨u⟩,hu⟩ := ex
  refine ⟨Y,⟨u⟩,?_,hu⟩
  have he : (2 / d) * d = 2 := by rcases hd with rfl | rfl <;> decide
  rw [u.dimension facts idx, hg, ← Nat.cast_mul, ← _root_.mul_assoc, he]

/-- An actual set of points in the reduction, using the residue homomorphism. -/
abbrev residuePoints [NumberField K] {v : Place K} (B : AbelianScheme (ringAt v)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ringAt v)))) ⟶ B.X

theorem PowerModels.fibre [NumberField K] {r : ℕ} (h : PowerModels P A r)
    {v : Place K} (B : AbelianScheme (ringAt v)) (p : P.A.X.left ⟶ B.X.left)
    (hp : IsBaseChange (ringAt v).subtype B.X P.A.X p) :
    ∃ (Y : AbelianScheme (ringAt v)) (q : A.X.left ⟶ Y.X.left),
      IsBaseChange (ringAt v).subtype Y.X A.X q ∧
      Nat.card (residuePoints Y) = Nat.card (residuePoints B) ^ r := by
  obtain ⟨Y,q,hq,he⟩ := h _ _ B p hp
  obtain ⟨e⟩ := he (Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue (ringAt v)))))
  refine ⟨Y,q,hq,?_⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.exists_power
#print axioms NumberFieldES.Lie.PowerModels.fibre