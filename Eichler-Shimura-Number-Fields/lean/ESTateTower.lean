import ESVarietyExtension

/-!
# Base change to an arbitrary chosen field of good reduction

The field in PotentiallyGoodAt comes with an abstract algebra structure.
The point comparison of ESTateTransport
is generalized here to such a scalar tower. Conjugating by the chosen
isomorphism of algebraic closures then identifies the two Tate kernels.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.GoodReduction
open CategoryTheory AlgebraicGeometry MonObj NumberField
open MainClauses.AbelianCuspForms (AbelianVariety GaloisGroup specAlong IsBaseChange Tate)

private abbrev rev {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

private theorem rev_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) : rev g ≫ rev f = rev (g.comp f) := by
  simp only [rev, CommRingCat.ofHom_comp, Spec.map_comp]

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
    {B : AbelianVariety K} {C : AbelianVariety L} {pr : C.X.left ⟶ B.X.left}
    (bc : IsBaseChange (algebraMap K L) B.X C.X pr)
    (c : AlgebraicClosure K ≃ₐ[L] AlgebraicClosure L)

include bc c in
theorem base_points_tower :
    ∃ e : Points C ≃* Points B, ∀ y, (e y).left =
      rev c.symm.toRingHom ≫ y.left ≫ pr := by
  let T := specAlong (algebraMap L (AlgebraicClosure L))
  let T' := Over.mk (T.hom ≫ rev (algebraMap K L))
  let T₀ := specAlong (algebraMap K (AlgebraicClosure K))
  let a : T₀ ⟶ T' := Over.homMk (rev c.symm.toRingHom) (by
    change rev _ ≫ rev _ ≫ rev _ = rev _
    rw [rev_comp, rev_comp]
    apply congrArg rev
    ext z
    exact (c.symm.commutes (algebraMap K L z)).trans
      (IsScalarTower.algebraMap_apply K L (AlgebraicClosure K) z).symm)
  let b : T' ⟶ T₀ := Over.homMk (rev c.toRingHom) (by
    change rev _ ≫ rev _ = rev _ ≫ rev _
    rw [rev_comp, rev_comp]
    apply congrArg rev
    ext z
    exact (congrArg c (IsScalarTower.algebraMap_apply K L (AlgebraicClosure K) z)).trans
      (c.commutes (algebraMap K L z)))
  have hab : a ≫ b = 𝟙 T₀ := by
    apply Over.OverMorphism.ext
    change rev _ ≫ rev _ = 𝟙 _
    rw [rev_comp, show c.symm.toRingHom.comp c.toRingHom = RingHom.id _ from
      RingHom.ext c.symm_apply_apply]
    exact Spec.map_id _
  have hba : b ≫ a = 𝟙 T' := by
    apply Over.OverMorphism.ext
    change rev _ ≫ rev _ = 𝟙 _
    rw [rev_comp, show c.toRingHom.comp c.symm.toRingHom = RingHom.id _ from
      RingHom.ext c.apply_symm_apply]
    exact Spec.map_id _
  let f (y : Points C) : T' ⟶ B.X := Over.homMk (y.left ≫ pr) (by
    rw [Category.assoc, bc.isPullback.w, ← Category.assoc, Over.w]
    rfl)
  have hf (u v : Points C) : f (u * v) = f u * f v :=
    Over.OverMorphism.ext (bc.mul T u v (f u) (f v) rfl rfl).symm
  let g : Points C →* Points B := {
    toFun := fun y => a ≫ f y
    map_one' := by
      have hu : f 1 = 1 := by
        have ht := hf 1 1
        rw [_root_.one_mul] at ht
        exact (mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [← ht, _root_.mul_one]))
      rw [hu, comp_one]
    map_mul' := fun u v => by rw [hf, comp_mul] }
  have hg : Function.Bijective g := by
    constructor
    · intro u v huv
      have hu : f u = f v := by
        change a ≫ f u = a ≫ f v at huv
        have e := congrArg (fun j => b ≫ j) huv
        simpa only [← Category.assoc, hba, Category.id_comp] using e
      apply Over.OverMorphism.ext
      apply bc.isPullback.hom_ext
      · exact congrArg Over.Hom.left hu
      · rw [Over.w, Over.w]
    · intro y
      let z : T' ⟶ B.X := b ≫ y
      have hz : z.left ≫ B.X.hom = T.hom ≫ rev (algebraMap K L) := Over.w z
      let t : Points C := Over.homMk (bc.isPullback.lift z.left T.hom hz)
        (bc.isPullback.lift_snd _ _ _)
      have ht : f t = z := Over.OverMorphism.ext (bc.isPullback.lift_fst _ _ _)
      refine ⟨t, ?_⟩
      change a ≫ f t = y
      rw [ht, show z = b ≫ y from rfl, ← Category.assoc, hab, Category.id_comp]
  exact ⟨MulEquiv.ofBijective g hg, fun _ => rfl⟩

include bc c in
theorem tate_kernel_tower {ℓ : ℕ} [Fact ℓ.Prime] (T : Tate ℓ B) (U : Tate ℓ C)
    (u : Gal(AlgebraicClosure K/L)) :
    T.ρ (u.restrictScalars K) = 1 ↔ U.ρ (c.autCongr u) = 1 := by
  obtain ⟨e, he⟩ := base_points_tower bc c
  let s := c.autCongr u
  let Z := specAlong (algebraMap L (AlgebraicClosure L))
  let t : Z ⟶ Z := Over.homMk (rev s.toRingHom) (by
    change rev _ ≫ rev _ = rev _
    rw [rev_comp]
    exact congrArg rev (RingHom.ext s.commutes))
  have hs : rev (u.restrictScalars K).toRingHom ≫ rev c.symm.toRingHom =
      rev c.symm.toRingHom ≫ rev s.toRingHom := by
    rw [rev_comp, rev_comp]
    apply congrArg rev
    apply RingHom.ext
    intro z
    change (u.restrictScalars K) (c.symm z) = c.symm (c ((u.restrictScalars K) (c.symm z)))
    rw [c.symm_apply_apply]
  symm
  apply tate_restriction U T e
  intro y
  have h' : FixedPoint s y ↔ t ≫ y = y := by
    exact ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg Over.Hom.left h⟩
  rw [h', ← e.injective.eq_iff]
  have hv : (e (t ≫ y)).left = rev (u.restrictScalars K).toRingHom ≫ (e y).left := by
    rw [he, he, ← Category.assoc (rev (u.restrictScalars K).toRingHom), hs]
    change rev _ ≫ (rev _ ≫ _) ≫ _ = (rev _ ≫ rev _) ≫ _ ≫ _
    simp only [Category.assoc]
  exact ⟨fun h => hv.symm.trans (congrArg Over.Hom.left h),
    fun h => Over.OverMorphism.ext (hv.trans h)⟩

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.base_points_tower
#print axioms NumberFieldES.GoodReduction.tate_kernel_tower
