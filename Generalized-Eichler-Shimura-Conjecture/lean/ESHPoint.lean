import ESHZero

/-!
# Positive degree cohomology of Spec ℚbar

The unit-object clause supplies a smooth projective variety isomorphic to
the base. After base change, transport the projective embedding along this
isomorphism to get a projective presentation of Spec ℚbar itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.Cohomology
open CategoryTheory AlgebraicGeometry
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open MainClauses.ArithmeticGeometry.Chow
open CharactersWithLocalConditions (Qb Fld)

theorem point_variety : IsVariety 0 (𝟙 (Spec (.of Qb))) := by
  let k : Fld := ⊥
  have h : TensorResult := Results.hasse_weil_smooth_proper.2.2.1.2
  obtain ⟨C,A,L,M,B,T,φ,Q,hT,_⟩ := h.2 k ℚ
  obtain ⟨X,hX,_,_⟩ := hT.unit.1
  let a := UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb)
  let p := Limits.pullback.snd X.f a
  have hp : IsIso p := by unfold p; infer_instance
  have hv : IsVariety X.d p :=
    Results.hasse_weil_smooth_proper.2.2.2.2 k X.X X.f X.d X.variety
  obtain ⟨_,n,e,he,hef⟩ := hv
  refine ⟨inferInstance,n,inv p ≫ e,inferInstance,?_⟩
  rw [Category.assoc,hef,IsIso.inv_hom_id]

theorem spec_subsingleton (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (hi : 0 < i) :
    Subsingleton (H ℓ (Spec (.of Qb)) i) :=
  high_zero point_variety ℓ (by simpa using hi)

theorem pull_through_point (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}}
    (p : X ⟶ Spec (.of Qb)) (q : Spec (.of Qb) ⟶ Y) (i : ℕ) (hi : 0 < i) :
    pull (ℓ := ℓ) (p ≫ q) i = 0 := by
  have := spec_subsingleton ℓ i hi
  rw [show pull (ℓ := ℓ) (p ≫ q) i = pull p i ∘ₗ pull q i from (weil ℓ).pull_comp p q i]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, show pull q i x = 0 from Subsingleton.elim _ _, map_zero,
    LinearMap.zero_apply]

end NumberFieldES.Cohomology

#print axioms NumberFieldES.Cohomology.point_variety
#print axioms NumberFieldES.Cohomology.spec_subsingleton
#print axioms NumberFieldES.Cohomology.pull_through_point