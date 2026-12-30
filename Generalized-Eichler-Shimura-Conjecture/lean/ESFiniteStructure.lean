import Mathlib

/-! Scalar structure of the completion at a finite prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology UniformSpace
open scoped Valued
namespace NumberFieldES.Hasse

theorem over_padic {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℚ_[p] (w.adicCompletion E)),
      FiniteDimensional ℚ_[p] (w.adicCompletion E) := by
  let v := HeightOneSpectrum.under (𝓞 ℚ) w
  have hover : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let T := WithVal (v.valuation ℚ)
  let A := v.adicCompletion ℚ
  let B := w.adicCompletion E
  let f : T →+* B := (algebraMap E B).comp
    ((algebraMap ℚ E).comp (WithVal.equiv (v.valuation ℚ)).toRingHom)
  let a : T → A := fun x => HeightOneSpectrum.adicCompletion.ofCompletion (x : Completion T)
  have ha : Continuous a := (HeightOneSpectrum.adicCompletion.continuous_ofCompletion ℚ v).comp
    (Completion.continuous_coe _)
  let m := w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ)
  have hm : 0 < m := Nat.mul_pos (w.asIdeal.ramificationIdx_pos (𝓞 ℚ))
    (w.asIdeal.inertiaDeg_pos (𝓞 ℚ))
  have eq (x : T) : ‖f x‖ = ‖a x‖ ^ m :=
    FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v w x.ofVal
  have hf : Continuous f := by
    apply continuous_of_continuousAt_zero f
    rw [ContinuousAt,map_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [eq]
    have h := (ha.norm.pow m).tendsto (0 : T)
    change Tendsto (fun x => ‖a x‖ ^ m) (𝓝 0) (𝓝 (‖a 0‖ ^ m)) at h
    rw [show a 0 = 0 from rfl,norm_zero,zero_pow hm.ne'] at h
    exact h
  let i : A →+* B := (Completion.extensionHom f hf).comp
    (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom
  have hi : Continuous i :=
    (show Continuous (Completion.extension f) from Completion.continuous_extension).comp
      (HeightOneSpectrum.adicCompletion.uniformEquiv ℚ v).continuous
  let _ : Algebra A B := i.toAlgebra
  have hsm : ContinuousSMul A B := ⟨show Continuous (fun p : A × B => i p.1 * p.2) from
    (hi.comp continuous_fst).mul continuous_snd⟩
  have ht : IsScalarTower ℚ A B := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hfin : Module.Finite A B := inferInstance
  let p := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let j : A ≃A[ℚ] ℚ_[p.val] := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let _ : Algebra ℚ_[p.val] B := (i.comp j.symm.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra A ℚ_[p.val] := j.toRingEquiv.toRingHom.toAlgebra
  have h' : IsScalarTower A ℚ_[p.val] B := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    exact congrArg i (j.symm_apply_apply x).symm
  exact ⟨p.val,inferInstance,inferInstance,Module.Finite.of_restrictScalars_finite A ℚ_[p.val] B⟩
end NumberFieldES.Hasse
#print axioms NumberFieldES.Hasse.over_padic
