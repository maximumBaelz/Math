import LieModelB
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie

variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K} {N r : ℕ}

/-- A product presentation with its coordinate sections. Only joint
monicity of the projections is needed, not the full universal property. -/
structure Power (P : Pair K ℂ) (A : AbelianVariety K) (r : ℕ) where
  inc : Fin r → (P.A.X ⟶ A.X)
  pr : Fin r → (A.X ⟶ P.A.X)
  mon_inc : ∀ j, IsMonHom (inc j)
  mon_pr : ∀ j, IsMonHom (pr j)
  diag : ∀ j, inc j ≫ pr j = 𝟙 _
  off : ∀ i j, i ≠ j → inc i ≫ pr j = 1
  joint : ∀ {Y} (a b : Y ⟶ A.X), (∀ j, a ≫ pr j = b ≫ pr j) → a = b

attribute [instance] Power.mon_inc Power.mon_pr

namespace Power
section
variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {U V W : C} [MonObj V] [MonObj W] [IsCommMonObj V] [IsCommMonObj W]
  {J : Type} (s : Finset J)

omit [MonObj V] [IsCommMonObj V] in
theorem comp_prod (u : U ⟶ V) (f : J → (V ⟶ W)) :
    u ≫ ∏ i ∈ s, f i = ∏ i ∈ s, u ≫ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, comp_mul, ih, Finset.prod_insert hi]

theorem prod_comp (f : J → (U ⟶ V)) (u : V ⟶ W) [IsMonHom u] :
    (∏ i ∈ s, f i) ≫ u = ∏ i ∈ s, f i ≫ u :=
  map_prod (IsMonHom.monoidHom u U) _ s

omit [IsCommMonObj V] in
theorem mon_prod (f : J → (V ⟶ W)) (hf : ∀ i, IsMonHom (f i)) :
    IsMonHom (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact (1 : Mon.mk V ⟶ Mon.mk W).isMonHom_hom
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    let x : Mon.mk V ⟶ Mon.mk W := { hom := f i, isMonHom_hom := hf i }
    let y : Mon.mk V ⟶ Mon.mk W := { hom := ∏ i ∈ t, f i, isMonHom_hom := ih }
    exact (x * y).isMonHom_hom
end

/-- If doubling is an endomorphism, the represented group is abelian. -/
theorem commOfRank (h : P.A.EndRank N) : IsCommMonObj P.A.X := by
  let i : EndZ P := ⟨𝟙 _, inferInstance⟩
  obtain ⟨u, hu⟩ := IntegralAction.add_end h i i
  have : IsMonHom (𝟙 P.A.X * 𝟙 P.A.X) := hu ▸ u.property
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  apply isMulCommutative_iff.mpr
  intro x y
  have he := mul_comp x y (𝟙 P.A.X * 𝟙 P.A.X)
  simp only [comp_mul, Category.comp_id] at he
  apply mul_left_cancel (a := x)
  apply mul_right_cancel (b := y)
  simpa only [_root_.mul_assoc] using he.symm

variable (U : Power P A r)

include U in
theorem comm [IsCommMonObj P.A.X] : IsCommMonObj A.X := by
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro X
  apply isMulCommutative_iff.mpr
  intro x y
  apply U.joint
  intro i
  rw [mul_comp, mul_comp, mul_comm]

theorem resolution [IsCommMonObj P.A.X] [IsCommMonObj A.X] :
    (∏ i, U.pr i ≫ U.inc i) = 𝟙 _ := by
  apply U.joint
  intro j
  rw [prod_comp, Category.id_comp, Finset.prod_eq_single j]
  · rw [Category.assoc, U.diag, Category.comp_id]
  · intro i _ hi
    rw [Category.assoc, U.off _ _ hi, comp_one]
  · simp

end Power
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.Power.resolution
#print axioms NumberFieldES.Lie.Power.commOfRank