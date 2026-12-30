import LiePowerC
import LieGeneralB
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie.Power

variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K} {r : ℕ}
    (U : Power P A r)

def entry (f : IntegralEnd A) (i j : Fin r) : EndZ P :=
  have : IsMonHom f.val := f.property
  ⟨U.inc j ≫ f.val ≫ U.pr i, inferInstance⟩

theorem entry_one (f : IntegralEnd A) (hf : f.val = 𝟙 _) (i j : Fin r) :
    (U.entry f i j).val = if i = j then 𝟙 _ else 1 := by
  change U.inc j ≫ f.val ≫ U.pr i = _
  rw [hf, Category.id_comp]
  split
  · subst i; exact U.diag _
  · rename_i h
    exact U.off _ _ (Ne.symm h)

theorem entry_add (f g h : IntegralEnd A) (he : h.val = f.val * g.val) (i j : Fin r) :
    (U.entry h i j).val = (U.entry f i j).val * (U.entry g i j).val := by
  change U.inc j ≫ h.val ≫ U.pr i = _
  rw [he, mul_comp, comp_mul]
  rfl

variable [IsCommMonObj P.A.X] [IsCommMonObj A.X]

theorem entry_injective : Function.Injective U.entry := by
  intro f g h
  have hh (j : Fin r) : U.inc j ≫ f.val = U.inc j ≫ g.val := by
    apply U.joint
    intro i
    rw [Category.assoc, Category.assoc]
    exact congrArg Subtype.val (congrFun (congrFun h i) j)
  have : IsMonHom f.val := f.property
  have : IsMonHom g.val := g.property
  apply Subtype.ext
  rw [← Category.id_comp f.val, ← Category.id_comp g.val, ← U.resolution,
    prod_comp, prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [Category.assoc, hh, Category.assoc]

theorem entry_mul (f g h : IntegralEnd A) (he : h.val = g.val ≫ f.val) (i j : Fin r) :
    (U.entry h i j).val = ∏ k, (U.entry g k j).val ≫ (U.entry f i k).val := by
  have : IsMonHom f.val := f.property
  have hi : IsMonHom (f.val ≫ U.pr i) := inferInstance
  change U.inc j ≫ h.val ≫ U.pr i = _
  rw [he, Category.assoc, ← Category.id_comp (f.val ≫ U.pr i), ← U.resolution, prod_comp,
    comp_prod, comp_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp only [entry, Category.assoc]

def assemble (x : Fin r → Fin r → EndZ P) : IntegralEnd A := by
  refine ⟨∏ i, ∏ j, U.pr j ≫ (x i j).val ≫ U.inc i, mon_prod _ _ ?_⟩
  intro i
  apply mon_prod
  intro j
  have : IsMonHom (x i j).val := (x i j).property
  infer_instance

theorem entry_assemble (x : Fin r → Fin r → EndZ P) (i j : Fin r) :
    U.entry (U.assemble x) i j = x i j := by
  apply Subtype.ext
  change U.inc j ≫ (∏ a, ∏ b, U.pr b ≫ (x a b).val ≫ U.inc a) ≫ U.pr i = _
  rw [prod_comp, comp_prod, Finset.prod_eq_single i]
  · rw [prod_comp, comp_prod, Finset.prod_eq_single j]
    · rw [Category.assoc, Category.assoc, U.diag, Category.comp_id, ← Category.assoc, U.diag,
        Category.id_comp]
    · intro b _ hb
      rw [← Category.assoc, ← Category.assoc, U.off _ _ (Ne.symm hb)]
      have : IsMonHom (x i b).val := (x i b).property
      simp
    · simp
  · intro a _ ha
    rw [prod_comp, comp_prod]
    apply Finset.prod_eq_one
    intro b _
    simp only [Category.assoc, U.off a i ha, comp_one]
  · simp

end NumberFieldES.Lie.Power
#print axioms NumberFieldES.Lie.Power.entry_assemble