import LieCentreB
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical TensorProduct
namespace NumberFieldES.Lie.Lattice
open Rationalize
variable {K : Type} [Field K] {P : Pair K ℂ} {N : ℕ} (I : Lattice P N)

theorem lift_from_range {A : Type} [Field A] (f : A →+* ℂ) (h : P.E ≤ f.fieldRange) :
    ∃ g : P.E →+* A, ∀ x, f (g x) = (x : ℂ) := by
  let u := Subfield.inclusion h
  let e := f.rangeRestrictFieldEquiv
  exact ⟨e.symm.toRingHom.comp u, fun x => congrArg Subtype.val (e.apply_symm_apply (u x))⟩

/-- Give the rationalization its E-algebra structure. The induced central
map agrees with the chosen character on all integral central maps. -/
theorem scalars [IsDomain I.Integral] :
    ∃ _ : Algebra P.E (RatRing I.Integral), ∀ e : P.A.Centre,
      algebraMap P.E (RatRing I.Integral) (P.toImageField e) =
      emb I.Integral (I.equiv.symm ⟨e.val, e.property.1⟩) := by
  have := I.flat_center
  have := I.finite_rat_center
  have := Rationalize.domain (Z I.Integral)
  let : Field (RatRing (Z I.Integral)) := fieldOfFiniteDimensional ℚ _
  let f := I.phiQ.toRingHom
  have he (e : P.A.Centre) : f (emb (Z I.Integral) (I.ofCentre e)) = P.φ e := by
    exact (I.phiQ_emb _).trans (congrArg P.φ (I.to_of e))
  have hE : P.E ≤ f.fieldRange := by
    apply Subfield.closure_le.mpr
    rintro x ⟨e, rfl⟩
    exact ⟨_, he e⟩
  obtain ⟨g, hg⟩ := lift_from_range (P := P) f hE
  let v := (centreMap I.Integral).toRingHom.comp g
  refine ⟨v.toAlgebra' (fun e => centreMap_central _ (g e)), ?_⟩
  intro e
  have hg' : g (P.toImageField e) = emb (Z I.Integral) (I.ofCentre e) :=
    f.injective ((hg _).trans (he e).symm)
  change centreMap I.Integral (g (P.toImageField e)) = _
  rw [hg', centreMap_emb]
  rfl

theorem rationalization [IsDomain I.Integral] :
    ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D),
      Nonempty (RationalModel P D) := by
  have := I.finite_rat
  have := Rationalize.domain I.Integral
  have hz : CharZero (RatRing I.Integral) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (RatRing I.Integral)).injective
  let : DivisionRing (RatRing I.Integral) := divisionRingOfFiniteDimensional ℚ _
  obtain ⟨alg, ha⟩ := I.scalars
  refine ⟨RatRing I.Integral, inferInstance, hz, alg, ⟨{
    emb := (emb I.Integral) ∘ I.equiv.symm
    inj := (injective I.Integral).comp I.equiv.symm.injective
    one := ?_
    add := ?_
    mul := ?_
    ctr := fun e => (ha e).symm
    den := ?_ }⟩⟩
  · intro f hf
    have ho : I.equiv.symm f = 1 := I.inj_fn ((I.fn_inv f).trans (hf.trans I.fn_one.symm))
    exact (congrArg (emb I.Integral) ho).trans (map_one _)
  · intro f g e he
    have hu : I.equiv.symm e = I.equiv.symm f + I.equiv.symm g := by
      apply I.inj_fn
      rw [fn_inv, fn_add, fn_inv, fn_inv, he]
    exact (congrArg (emb I.Integral) hu).trans (map_add _ _ _)
  · intro f g e he
    have hu : I.equiv.symm e = I.equiv.symm f * I.equiv.symm g := by
      apply I.inj_fn
      rw [fn_inv, fn_mul, fn_inv, fn_inv, he]
    exact (congrArg (emb I.Integral) hu).trans (map_mul _ _ _)
  · intro x
    obtain ⟨n, a, hn, ha⟩ := clear I.Integral x
    exact ⟨n, I.equiv a, hn, (congrArg (emb I.Integral) (I.equiv.symm_apply_apply a)).trans ha⟩

theorem exists_of_cancellation (h : P.A.EndRank N)
    (hc : ∀ f g : EndZ P, f.val ≠ 1 → f.val ≫ g.val = 1 → g.val = 1) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D),
      Nonempty (RationalModel P D) := by
  obtain ⟨J⟩ := ofRank h
  have := J.domain hc
  exact J.rationalization

end NumberFieldES.Lie.Lattice
#print axioms NumberFieldES.Lie.Lattice.exists_of_cancellation