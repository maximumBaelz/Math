import LieLiftD
import LieAlgebraE
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie.Frame

variable {K : Type} [Field K] {P : Pair K ℂ} {τ : K →+* ℂ} {d : ℕ}
    (F : Frame P τ d) (L : Subfield ℂ) (hK : ∀ a, τ a ∈ L)
    (hE : P.E ≤ L)

def lifted (x : Fin d → ℂ) : JPoint L hK P := (over_factor L hK F x).choose

@[simp] theorem incl_lifted (x : Fin d → ℂ) :
    incl L hK ≫ F.lifted L hK x = F.vec x := (over_factor L hK F x).choose_spec

theorem lift_add (x y : Fin d → ℂ) :
    F.lifted L hK (x + y) = F.lifted L hK x * F.lifted L hK y := by
  apply lift_cancel L hK
  rw [comp_mul, incl_lifted, incl_lifted, incl_lifted, F.vec_add]

theorem lift_zero : F.lifted L hK 0 = 1 := by
  apply lift_cancel L hK
  rw [incl_lifted, comp_one, F.vec_zero]

theorem lift_smul (c : ℂ) (x : Fin d → ℂ) :
    F.lifted L hK (c • x) = liftMap L hK (times L c) ≫ F.lifted L hK x := by
  apply lift_cancel L hK
  rw [incl_lifted]
  apply Over.OverMorphism.ext
  rw [F.vec_smul, ← F.incl_lifted L hK x, Over.comp_left, Over.comp_left,
    Over.comp_left, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (F.lifted L hK x).left) (base_scale L c)

theorem lift_action (f : EndZ P) (x : Fin d → ℂ) :
    F.lifted L hK (F.action f x) = F.lifted L hK x ≫ f.1 := by
  apply lift_cancel L hK
  rw [← Category.assoc, incl_lifted, incl_lifted, F.vec_action]

include hE in
theorem image (r : ℂ →ₗ[L] ℂ) (x : Fin d → ℂ) :
    incl L hK ≫ liftMap L hK r ≫ F.lifted L hK x ∈ Set.range F.pt := by
  have scal (c : L) : scale c ≫ (incl L hK ≫ liftMap L hK r ≫ F.lifted L hK x).left =
      (incl L hK ≫ liftMap L hK r ≫ F.lifted L hK ((c : ℂ) • x)).left := by
    rw [lift_smul, ← Category.assoc (liftMap L hK r), lift_comm, Category.assoc]
    let y := liftMap L hK r ≫ F.lifted L hK x
    change scale c ≫ (incl L hK ≫ y).left =
      (incl L hK ≫ liftMap L hK (times L c) ≫ y).left
    rw [Over.comp_left, Over.comp_left, Over.comp_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ y.left) (base_scale L c)
  apply (F.range_iff _).mpr
  constructor
  · simpa only [Subfield.coe_zero, zero_smul, F.lift_zero, comp_one] using scal 0
  · intro e
    have h := scal (⟨P.φ e, hE (P.toImageField e).property⟩ : L)
    refine Eq.trans ?_ h.symm
    let f : EndZ P := ⟨e.1, e.2.1⟩
    have ha : F.action f x = P.φ e • x := by rw [show F.action f = _ from F.action_centre e]; rfl
    change _ = (incl L hK ≫ liftMap L hK r ≫ F.lifted L hK (P.φ e • x)).left
    rw [← ha, F.lift_action]
    simp only [Category.assoc, f]

def op (r : ℂ →ₗ[L] ℂ) (x : Fin d → ℂ) : Fin d → ℂ :=
  (F.image L hK hE r x).choose.toAdd

theorem apply_op (r : ℂ →ₗ[L] ℂ) (x : Fin d → ℂ) :
    F.vec (F.op L hK hE r x) = incl L hK ≫ liftMap L hK r ≫ F.lifted L hK x :=
  (F.image L hK hE r x).choose_spec

theorem lift_op (r : ℂ →ₗ[L] ℂ) (x : Fin d → ℂ) :
    F.lifted L hK (F.op L hK hE r x) = liftMap L hK r ≫ F.lifted L hK x := by
  apply lift_cancel L hK
  rw [incl_lifted, apply_op]

def T (r : ℂ →ₗ[L] ℂ) : Module.End L (Fin d → ℂ) where
  toFun := F.op L hK hE r
  map_add' x y := by
    apply F.vec_inj
    rw [F.vec_add, apply_op, apply_op, apply_op, lift_add, comp_mul, comp_mul]
  map_smul' c x := by
    apply F.vec_inj
    rw [RingHom.id_apply]
    change F.vec (F.op L hK hE r ((c : ℂ) • x)) = F.vec ((c : ℂ) • F.op L hK hE r x)
    rw [← F.incl_lifted L hK _, ← F.incl_lifted L hK ((c : ℂ) • _), lift_op, lift_smul,
      lift_smul, lift_op, ← Category.assoc (liftMap L hK r), lift_comm, Category.assoc]


theorem lift_T (r : ℂ →ₗ[L] ℂ) (x : Fin d → ℂ) :
    F.lifted L hK (F.T L hK hE r x) = liftMap L hK r ≫ F.lifted L hK x :=
  F.lift_op L hK hE r x

theorem commute_T (r : ℂ →ₗ[L] ℂ) (f : EndZ P) (x : Fin d → ℂ) :
    F.T L hK hE r (F.action f x) = F.action f (F.T L hK hE r x) := by
  apply F.vec_inj
  rw [← F.incl_lifted L hK _, ← F.incl_lifted L hK (F.action f _),
    lift_T, lift_action, lift_action, lift_T, Category.assoc]

theorem idempotent (p : ℂ →ₗ[L] L) (c : ℂ) (x : Fin d → ℂ) :
    F.T L hK hE (project L p) (c • F.T L hK hE (project L p) x) =
      (p c) • F.T L hK hE (project L p) x := by
  apply F.vec_inj
  change F.vec _ = F.vec ((p c : ℂ) • F.T L hK hE (project L p) x)
  rw [← F.incl_lifted L hK _, ← F.incl_lifted L hK ((p c : ℂ) • _), lift_T, lift_smul, lift_T,
    lift_smul, lift_T]
  rw [← Category.assoc (liftMap L hK (times L c)), ← Category.assoc (liftMap L hK (project L p)),
    project_twice, Category.assoc]

theorem proj_ne (p : ℂ →ₗ[L] L) (hp : p 1 = 1) (hd : 0 < d) :
    Nontrivial (LinearMap.range (F.T L hK hE (project L p))) := by
  let x : Fin d → ℂ := fun _ => 1
  have hn : x ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hd⟩)
  by_contra! h
  apply hn
  apply F.vec_inj
  rw [← F.incl_lifted L hK x, ← F.incl_lifted L hK 0]
  apply congrArg (incl L hK ≫ ·)
  apply Over.OverMorphism.ext
  apply joint L p hp
  intro c
  have hz : F.T L hK hE (project L p) (c • x) = 0 :=
    congrArg Subtype.val (Subsingleton.elim
      ((F.T L hK hE (project L p)).rangeRestrict (c • x)) 0)
  have he := congrArg (F.vec) hz
  change F.vec (F.op L hK hE (project L p) (c • x)) = _ at he
  rw [apply_op, lift_smul, ← F.incl_lifted L hK 0] at he
  have he0 : liftMap L hK (project L p) ≫ liftMap L hK (times L c) ≫ F.lifted L hK 0 =
      F.lifted L hK 0 := by rw [lift_zero, comp_one, comp_one]
  have hg : incl L hK ≫ liftMap L hK (project L p) ≫ liftMap L hK (times L c) ≫ F.lifted L hK x =
      incl L hK ≫ liftMap L hK (project L p) ≫ liftMap L hK (times L c) ≫ F.lifted L hK 0 :=
    he.trans (congrArg (incl L hK ≫ ·) he0.symm)
  exact congrArg Over.Hom.left hg

end NumberFieldES.Lie.Frame
#print axioms NumberFieldES.Lie.Frame.proj_ne

