import ESGoodOver

/-!
# Base change exists and preserves the abelian variety structure

The group object is pulled back by the monoidal pullback functor.
The adjunction sends multiplication of points to multiplication after
base change. This supplies the scheme-theoretic existence needed for
the good-reduction statement of Corollary 5.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace NumberFieldES.GoodReduction
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField Module
open MainClauses.AbelianCuspForms (AbelianVariety IsBaseChange)
open scoped CategoryTheory.Obj

variable {K : Type} [Field K] (B : AbelianVariety K)

theorem exists_base_change (L : Type) [Field L] [Algebra K L] :
    ∃ (C : AbelianVariety L) (pr : C.X.left ⟶ B.X.left),
      IsBaseChange (algebraMap K L) B.X C.X pr := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let F := Over.pullback f
  let C : AbelianVariety L := {
    X := F.obj B.X
    grp := by unfold F; infer_instance
    isProper := by change IsProper (pullback.snd B.X.hom f); infer_instance
    geomIntegral := by change GeometricallyIntegral (pullback.snd B.X.hom f); infer_instance }
  let P := Over.mapPullbackAdj f
  refine ⟨C, pullback.fst B.X.hom f, ⟨IsPullback.of_hasPullback _ _, ?_⟩⟩
  intro T x y x' y' hx hy
  let e := P.homEquiv T B.X
  have he (a b : (Over.map f).obj T ⟶ B.X) : e (a * b) = e a * e b := by
    change P.unit.app T ≫ F.map (a * b) = (P.unit.app T ≫ F.map a) * (P.unit.app T ≫ F.map b)
    rw [F.map_mul, comp_mul]
  have ex : e x' = x := e.eq_symm_apply.mp (Over.OverMorphism.ext hx)
  have ey : e y' = y := e.eq_symm_apply.mp (Over.OverMorphism.ext hy)
  have hxy : x' * y' = e.symm (x * y) := by
    apply e.eq_symm_apply.mpr
    rw [he, ex, ey]
  exact congrArg Over.Hom.left hxy

theorem all_base_changes [NumberField K] : HasBaseChanges B :=
  fun L _ => exists_base_change B L

variable [NumberField K] (A : InertiaData.{0,0} K)

/-- The reduction criterion on the actual base-changed varieties
follows from the full inertia images. -/
theorem reduction_from_tate_images (H : TateImages B A) :
    A.ReductionCriterion (GoodOver B) :=
  geometric_criterion B A H (all_base_changes B)

/-- Corollary 5 with actual abelian varieties. The remaining global
character theorem is stated independently of abelian varieties. -/
theorem corollary5_for_variety {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput) (gw : GrunwaldWang K) :
    (∀ n ∈ GoodDegrees (GoodOver B), A.M₀ ∣ n) ∧
    (∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀))) ∧
    (¬ 8 ∣ A.M₀ → IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀) :=
  geometric_corollary5 B A H (all_base_changes B) models theory gw

theorem corollary5_for_rational_centre {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput)
    (hE : finrank ℚ E = 1) (gw : GrunwaldWang K) :
    A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀ :=
  geometric_corollary5_rational B A H (all_base_changes B) models theory hE gw

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.reduction_from_tate_images
#print axioms NumberFieldES.GoodReduction.corollary5_for_variety
#print axioms NumberFieldES.GoodReduction.corollary5_for_rational_centre
#print axioms NumberFieldES.GoodReduction.exists_base_change
#print axioms NumberFieldES.GoodReduction.all_base_changes