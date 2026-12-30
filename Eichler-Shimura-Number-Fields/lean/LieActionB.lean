import ArbitraryES

/-! The Lie eigenspace in the upstream statement and its endomorphisms. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie

variable {K : Type} [Field K] (P : Pair K ℂ) (τ : K →+* ℂ) (d : ℕ)

abbrev Source := specAlong ((algebraMap ℂ (DualNumber ℂ)).comp τ)
abbrev Point := Source τ ⟶ P.A.X
abbrev EndZ := {f : P.A.X ⟶ P.A.X // IsMonHom f}

structure Frame where
  pt : Multiplicative (Fin d → ℂ) →* Point P τ
  inj : Function.Injective pt
  scale_pt : ∀ (c : ℂ) (x : Fin d → ℂ),
    (pt (.ofAdd (c • x))).left = scale c ≫ (pt (.ofAdd x)).left
  range_iff : ∀ y, y ∈ Set.range pt ↔
    scale 0 ≫ y.left = (1 : Point P τ).left ∧
    ∀ e : P.A.Centre, (y ≫ e.1).left = scale (P.φ e) ≫ y.left

variable {P τ d}

theorem frame_iff : P.LieDim τ d ↔ Nonempty (Frame P τ d) := by
  constructor
  · rintro ⟨i, hi, hs, hr⟩
    exact ⟨i, hi, hs, hr⟩
  · rintro ⟨F⟩
    exact ⟨F.pt, F.inj, F.scale_pt, F.range_iff⟩

namespace Frame

variable (F : Frame P τ d)

def vec (x : Fin d → ℂ) : Point P τ := F.pt (.ofAdd x)

theorem vec_inj : Function.Injective F.vec := fun _ _ h =>
  Multiplicative.ofAdd.injective (F.inj h)

@[simp] theorem vec_add (x y : Fin d → ℂ) :
    F.vec (x + y) = F.vec x * F.vec y := F.pt.map_mul _ _

@[simp] theorem vec_zero : F.vec 0 = 1 := F.pt.map_one

theorem vec_smul (a : ℂ) (x : Fin d → ℂ) :
    (F.vec (a • x)).left = scale a ≫ (F.vec x).left := F.scale_pt a x

theorem stable (f : EndZ P) (x : Fin d → ℂ) :
    F.vec x ≫ f.1 ∈ Set.range F.pt := by
  obtain ⟨h0, hc⟩ := (F.range_iff (F.vec x)).mp ⟨_, rfl⟩
  apply (F.range_iff _).mpr
  have : IsMonHom f.1 := f.2
  constructor
  · rw [Over.comp_left, ← Category.assoc, h0, ← Over.comp_left, one_comp]
  · intro e
    rw [Category.assoc, ← e.2.2 f.1 f.2, ← Category.assoc, Over.comp_left,
      hc, Category.assoc, Over.comp_left]

def action (f : EndZ P) : Module.End ℂ (Fin d → ℂ) where
  toFun x := ((F.stable f x).choose).toAdd
  map_add' x y := by
    have : IsMonHom f.1 := f.2
    apply F.vec_inj
    have he (z) : F.vec ((F.stable f z).choose).toAdd = F.vec z ≫ f.1 :=
      (F.stable f z).choose_spec
    refine (he (x + y)).trans ?_
    rw [F.vec_add, mul_comp]
    exact (F.vec_add _ _ |>.trans (congrArg₂ (· * ·) (he x) (he y))).symm
  map_smul' a x := by
    apply F.vec_inj
    apply Over.OverMorphism.ext
    have he (z) : F.vec ((F.stable f z).choose).toAdd = F.vec z ≫ f.1 :=
      (F.stable f z).choose_spec
    rw [RingHom.id_apply, F.vec_smul, he, he, Over.comp_left, Over.comp_left, F.vec_smul,
      Category.assoc]

theorem vec_action (f : EndZ P) (x : Fin d → ℂ) :
    F.vec (F.action f x) = F.vec x ≫ f.1 := (F.stable f x).choose_spec

theorem action_one (f : EndZ P) (h : f.1 = 𝟙 _) : F.action f = 1 := by
  apply LinearMap.ext
  intro x
  apply F.vec_inj
  rw [F.vec_action, h, Category.comp_id]
  rfl

theorem action_mul (f g h : EndZ P) (he : h.1 = g.1 ≫ f.1) :
    F.action h = F.action f * F.action g := by
  apply LinearMap.ext
  intro x
  apply F.vec_inj
  change F.vec (F.action h x) = F.vec (F.action f (F.action g x))
  rw [F.vec_action, F.vec_action, F.vec_action, he, Category.assoc]

theorem action_add (f g h : EndZ P) (he : h.1 = f.1 * g.1) :
    F.action h = F.action f + F.action g := by
  apply LinearMap.ext
  intro x
  apply F.vec_inj
  change F.vec (F.action h x) = F.vec (F.action f x + F.action g x)
  rw [F.vec_action, F.vec_add, F.vec_action, F.vec_action, he, comp_mul]

theorem action_centre (e : P.A.Centre) :
    F.action ⟨e.1, e.2.1⟩ = P.φ e • (1 : Module.End ℂ (Fin d → ℂ)) := by
  apply LinearMap.ext
  intro x
  apply F.vec_inj
  change F.vec (F.action _ x) = F.vec (P.φ e • x)
  rw [F.vec_action]
  apply Over.OverMorphism.ext
  rw [F.vec_smul]
  exact ((F.range_iff (F.vec x)).mp ⟨_, rfl⟩).2 e

end Frame
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.Frame.action_centre
