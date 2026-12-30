import LieSplitB
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open MainClauses.AbelianCuspForms
open Module
open scoped Classical TensorProduct
namespace NumberFieldES.Lie

/-- Transport a split matrix algebra across an isomorphism of fields. -/
theorem transport {E J L D : Type} [Field E] [Field J] [Field L] [Algebra E J] [Algebra E L]
    [Ring D] [Algebra E D] {d : ℕ} (e : J ≃ₐ[E] L)
    (s : (L ⊗[E] D) ≃ₐ[L] Matrix (Fin d) (Fin d) L) :
    Nonempty ((J ⊗[E] D) ≃ₐ[J] Matrix (Fin d) (Fin d) J) := by
  let u : (J ⊗[E] D) ≃ₐ[E] (L ⊗[E] D) := Algebra.TensorProduct.congr e (.refl)
  let v : Matrix (Fin d) (Fin d) L ≃+* Matrix (Fin d) (Fin d) J := e.symm.toRingEquiv.mapMatrix
  refine ⟨AlgEquiv.ofRingEquiv (f := (u.toRingEquiv.trans s.toRingEquiv).trans v) ?_⟩
  intro x
  have hu : u (algebraMap J (J ⊗[E] D) x) = algebraMap L (L ⊗[E] D) (e x) := by
    change u (x ⊗ₜ[E] (1 : D)) = (e x) ⊗ₜ[E] (1 : D)
    simp [u]
  change v (s (u _)) = _
  rw [hu, s.commutes]
  ext i j
  change e.symm ((algebraMap L (Matrix (Fin d) (Fin d) L) (e x)) i j) = _
  rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
  split <;> simp

variable {K : Type} [Field K] {P : Pair K ℂ} {d : ℕ} [NumberField P.E]
    {D : Type} [DivisionRing D] [Algebra P.E D] [CharZero D]
    (R : RationalModel P D) (J : Type) [Field J] [Algebra P.E J]

include R in
/-- Split over every finite E-field receiving K, without assuming any
basis, field of definition, or size of a tangent representation. -/
theorem split_field [FiniteDimensional P.E J] (ι : K →+* J) (hd : 0 < d) (hi : P.Index d)
    (h : ∀ τ : K →+* ℂ, P.LieDim τ d) :
    Nonempty ((J ⊗[P.E] D) ≃ₐ[J] Matrix (Fin d) (Fin d) J) := by
  let f : J →ₐ[P.E] ℂ := IsAlgClosed.lift
  let L := f.fieldRange.toSubfield
  let : Algebra P.E L := f.fieldRange.algebra
  let : IsScalarTower P.E L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : J ≃ₐ[P.E] L := f.equivFieldRange
  let : FiniteDimensional P.E L := Module.Finite.of_surjective e.toLinearMap e.surjective
  let τ := f.toRingHom.comp ι
  have hK (a : K) : τ a ∈ L := ⟨ι a, rfl⟩
  obtain ⟨s⟩ := split_at L R hK hd hi (h τ)
  exact transport e s

include R in
theorem split_factor [NumberField K] (q : (P.E ⊗[ℚ] K) →ₐ[P.E] J)
    (hq : Function.Surjective q) (hd : 0 < d) (hi : P.Index d)
    (h : ∀ τ : K →+* ℂ, P.LieDim τ d) :
    Nonempty ((J ⊗[P.E] D) ≃ₐ[J] Matrix (Fin d) (Fin d) J) := by
  let : FiniteDimensional P.E J := Module.Finite.of_surjective q.toLinearMap hq
  let ι : K →+* J := q.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  exact split_field R J ι hd hi h

end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.split_factor