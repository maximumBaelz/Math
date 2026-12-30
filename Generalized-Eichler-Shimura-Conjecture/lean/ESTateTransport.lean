import Challenge
import ESCyclic

/-!
# The kernel of Tate action can be tested on geometric torsion points

The input for a change of base field is the usual equivariant
identification of geometric points. It involves neither good reduction
nor a restriction law for the chosen Tate matrices.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.GoodReduction
open CategoryTheory AlgebraicGeometry MonObj NumberField Matrix
open MainClauses.AbelianCuspForms (Tate AbelianVariety GaloisGroup specAlong)

variable {K L : Type} [Field K] [Field L] {ℓ : ℕ} [Fact ℓ.Prime]

abbrev Points (B : AbelianVariety K) :=
  specAlong (algebraMap K (AlgebraicClosure K)) ⟶ B.X

def FixedPoint {B : AbelianVariety K} (g : GaloisGroup K) (y : Points B) : Prop :=
  Spec.map (CommRingCat.ofHom (g : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ y.left = y.left

private theorem bounded_zero {z : ℚ_[ℓ]} (h : ∀ c : ℚ_[ℓ], ‖c * z‖ ≤ 1) : z = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] 1
  have hs := h (c / z)
  rw [div_mul_cancel₀ _ hn] at hs
  exact hc.not_ge hs


theorem tate_trivial_iff {B : AbelianVariety K} (T : Tate ℓ B) (g : GaloisGroup K) :
    T.ρ g = 1 ↔ ∀ y : Points B, (∃ m : ℕ, y ^ ℓ ^ m = 1) → FixedPoint g y := by
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := (T.range y).mpr hy
    unfold FixedPoint
    have hgal := T.gal g x.toAdd
    rw [h, Units.val_one, one_mulVec] at hgal
    exact hgal.symm
  · intro h
    apply Units.ext
    apply Matrix.mulVec_injective
    funext x
    rw [Units.val_one, one_mulVec]
    have he (u : Fin T.N → ℚ_[ℓ]) :
        T.p (.ofAdd ((T.ρ g).val *ᵥ u)) = T.p (.ofAdd u) := by
      apply Over.OverMorphism.ext
      rw [T.gal]
      exact h _ ((T.range _).mp ⟨_, rfl⟩)
    apply sub_eq_zero.mp
    funext i
    apply bounded_zero
    intro c
    have hz : T.p (.ofAdd ((T.ρ g).val *ᵥ (c • x) - c • x)) = 1 := by
      change T.p ((Multiplicative.ofAdd ((T.ρ g).val *ᵥ (c • x))) /
        Multiplicative.ofAdd (c • x)) = 1
      rw [map_div, he, div_eq_one]
    have hb := (T.ker _).mp hz i
    rw [Matrix.mulVec_smul, ← smul_sub] at hb
    exact hb

/-- Equivariance for geometric points compares kernels of arbitrary
choices of Tate matrices, without choosing compatible bases. -/
theorem tate_restriction {B : AbelianVariety K} {C : AbelianVariety L}
    (T : Tate ℓ B) (U : Tate ℓ C) (e : Points B ≃* Points C)
    (g : GaloisGroup K) (s : GaloisGroup L)
    (he : ∀ y, FixedPoint g y ↔ FixedPoint s (e y)) :
    T.ρ g = 1 ↔ U.ρ s = 1 := by
  rw [tate_trivial_iff, tate_trivial_iff]
  constructor
  · intro h z hz
    obtain ⟨y,rfl⟩ := e.surjective z
    obtain ⟨m,hm⟩ := hz
    apply (he y).mp
    exact h y ⟨m, e.injective (by rw [map_pow, hm, map_one])⟩
  · intro h y hy
    obtain ⟨m,hm⟩ := hy
    exact (he y).mpr (h _ ⟨m, by rw [← map_pow, hm, map_one]⟩)

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.tate_trivial_iff
#print axioms NumberFieldES.GoodReduction.tate_restriction


/-!
# Restriction of the Tate kernel from the cartesian square of abelian varieties

Pullback identifies geometric points and respects their multiplication.
Changing the algebraic closure intertwines the two Galois actions.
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

variable {K : Type} [Field K] {L : Extension K}
    {B : AbelianVariety K} {C : AbelianVariety L} {pr : C.X.left ⟶ B.X.left}
    (bc : IsBaseChange (algebraMap K L) B.X C.X pr)
    (c : AlgebraicClosure K ≃ₐ[L] AlgebraicClosure L)

include bc c in
theorem base_points :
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
    exact c.symm.commutes (algebraMap K L z))
  let b : T' ⟶ T₀ := Over.homMk (rev c.toRingHom) (by
    change rev _ ≫ rev _ = rev _ ≫ rev _
    rw [rev_comp, rev_comp]
    apply congrArg rev
    ext z
    exact c.commutes (algebraMap K L z))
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
theorem base_change_tate {ℓ : ℕ} [Fact ℓ.Prime] (T : Tate ℓ B) (U : Tate ℓ C)
    (u : L.fixingSubgroup) :
    T.ρ u.val = 1 ↔ U.ρ (c.autCongr (L.fixingSubgroupEquiv u)) = 1 := by
  obtain ⟨e, he⟩ := base_points bc c
  let s := c.autCongr (L.fixingSubgroupEquiv u)
  let Z := specAlong (algebraMap L (AlgebraicClosure L))
  let t : Z ⟶ Z := Over.homMk (rev s.toRingHom) (by
    change rev _ ≫ rev _ = rev _
    rw [rev_comp]
    exact congrArg rev (RingHom.ext s.commutes))
  have hs : rev u.val.toRingHom ≫ rev c.symm.toRingHom =
      rev c.symm.toRingHom ≫ rev s.toRingHom := by
    rw [rev_comp, rev_comp]
    apply congrArg rev
    apply RingHom.ext
    intro z
    change u.val (c.symm z) = c.symm (c (u.val (c.symm z)))
    rw [c.symm_apply_apply]
  symm
  apply tate_restriction U T e
  intro y
  have h' : FixedPoint s y ↔ t ≫ y = y := by
    exact ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg Over.Hom.left h⟩
  rw [h', ← e.injective.eq_iff]
  have hv : (e (t ≫ y)).left = rev u.val.toRingHom ≫ (e y).left := by
    rw [he, he, ← Category.assoc (rev u.val.toRingHom), hs]
    change rev _ ≫ (rev _ ≫ _) ≫ _ = (rev _ ≫ rev _) ≫ _ ≫ _
    simp only [Category.assoc]
  exact ⟨fun h => hv.symm.trans (congrArg Over.Hom.left h),
    fun h => Over.OverMorphism.ext (hv.trans h)⟩

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.base_points
#print axioms NumberFieldES.GoodReduction.base_change_tate