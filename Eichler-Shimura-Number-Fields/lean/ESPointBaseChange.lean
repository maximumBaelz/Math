import ESTatePoints
/-! The map of geometric points induced by group-scheme base change. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix Module CategoryTheory AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms
open CharactersWithLocalConditions (Fld Qb)
open scoped Classical TensorProduct
namespace NumberFieldES.Uniformization

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {A : AbelianVariety K} {B : AbelianVariety L}
    {pr : B.X.left ⟶ A.X.left}

theorem map_baseChange (h : IsBaseChange (algebraMap K L) A.X B.X pr) :
    ∃ f : Points B →* Points A, Function.Injective f ∧
      ∀ (e : A.X ⟶ A.X) (e' : B.X ⟶ B.X), e'.left ≫ pr = pr ≫ e.left →
      ∀ y : Points B, f (y ≫ e') = f y ≫ e := by
  let : IsAlgClosure K (AlgebraicClosure L) := IsAlgClosure.ofAlgebraic K L _
  let e := IsAlgClosure.equiv K (AlgebraicClosure L) (AlgebraicClosure K)
  let t := specAlong (algebraMap L (AlgebraicClosure L))
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let z := Over.mk (t.hom ≫ b)
  let f (x : Points B) : z ⟶ A.X := Over.homMk (x.left ≫ pr) (by
    rw [Category.assoc, h.isPullback.w, ← Category.assoc, Over.w]
    rfl)
  have hf (x y : Points B) : f (x*y) = f x * f y := by
    apply Over.OverMorphism.ext
    exact (h.mul t x y (f x) (f y) rfl rfl).symm
  let d : specAlong (algebraMap K (AlgebraicClosure K)) ⟶ z :=
    Over.homMk (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)) (by
      change _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      exact e.commutes a)
  let t' (x : Points B) : Points A := d ≫ f x
  have ht (x y : Points B) : t' (x*y) = t' x * t' y := by
    rw [show t' (x*y) = d ≫ f (x*y) from rfl, hf, comp_mul]
  refine ⟨MonoidHom.mk' t' ht, ?_, ?_⟩
  case refine_2 =>
    intro φ u hu y
    change d ≫ f (y ≫ u) = (d ≫ f y) ≫ φ
    rw [Category.assoc]
    apply congrArg (d ≫ ·)
    apply Over.OverMorphism.ext
    change (y.left ≫ u.left) ≫ pr = (y.left ≫ pr) ≫ φ.left
    rw [Category.assoc, hu, Category.assoc]
  intro x y he
  change d ≫ f x = d ≫ f y at he
  have hp := congrArg Over.Hom.left he
  rw [Over.comp_left, Over.comp_left] at hp
  let inv := Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)
  have hi : inv ≫ d.left = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    have hie : CommRingCat.ofHom e.toRingEquiv.toRingHom ≫
        CommRingCat.ofHom e.symm.toRingEquiv.toRingHom = 𝟙 _ := by
      ext a
      exact e.symm_apply_apply a
    rw [hie, Spec.map_id]
  apply Over.OverMorphism.ext
  apply h.isPullback.hom_ext
  · have hxy := congrArg (fun m => inv ≫ m) hp
    simp only [← Category.assoc, hi, Category.id_comp] at hxy
    exact hxy
  · rw [Over.w, Over.w]

end NumberFieldES.Uniformization
#print axioms NumberFieldES.Uniformization.map_baseChange
