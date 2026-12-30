import ESSpanTestsA
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Qb Zb IsFrob)
open WeilDeligneTheory (ptV Pt WeilDeligneRep₂ LocalInertiaGroup)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open NumberFieldES.Conductor (J)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open Ramification
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {ℓ : ℕ} [Fact ℓ.Prime]


theorem conj_transfer {t : Rep k ℓ 2} (c : Qb ≃ₐ[k] AlgebraicClosure k)
    {V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2} {i : ℂ →+* PadicAlgCl ℓ}
    (iso : V.Iso (U.map i))
    (att : WeilDeligneTheory.IsAttachedWeilDeligne (ptV k v).k (ptV k v).P
      (matrixOf (cohomology c t.toMonoidHom)) V)
    (hn : U.N = 0) :
    ∃ X : GL (Fin 2) (PadicAlgCl ℓ), ∀ w : (ptV k v).W,
      (w.val ∈ J (ptV k v) ∨ IsFrob (ptV k v).k (ptV k v).P w.val⁻¹) →
      ∃ σ : GaloisGroup k, i.mapMatrix (U.ρ w) = X.val * (t σ).valᵀ * (X⁻¹).val := by
  obtain ⟨b,τ,hb,_,e⟩ := att
  obtain ⟨X,f,g⟩ := iso
  have hn' : V.N = 0 := by
    apply X.isUnit.mul_left_cancel
    rw [f,mul_zero]
    change i.mapMatrix U.N * X.val = 0
    rw [hn,map_zero,zero_mul]
  refine ⟨X, ?_⟩
  intro w hw
  have hm : matrixOf (cohomology c t.toMonoidHom) w.val = V.ρ w := by
    have d : ∃ a : ℤ, ∃ x ∈ J (ptV k v), w.val = b ^ a * x := by
      rcases hw with hu|hf
      · exact ⟨0,_,hu,by simp⟩
      · refine ⟨1,(w.val⁻¹ * b)⁻¹, Subgroup.inv_mem _ ?_, ?_⟩
        · simpa using frob_ratio (x := ptV k v) hb hf
        · rw [zpow_one,_root_.mul_inv_rev,inv_inv,mul_inv_cancel_left]
    obtain ⟨a,x,hx,he⟩ := d
    rw [e a x hx w he,hn',smul_zero,IsNilpotent.exp_zero,mul_one]
  have hf : w.val ∈ k.fixingSubgroup := by
    rcases hw with h|h
    · exact h.2
    · simpa using Subgroup.inv_mem k.fixingSubgroup h.1
  let u : Gal(Qb/k) := k.fixingSubgroupEquiv ⟨w.val,hf⟩
  let σ := (c.autCongr u)⁻¹
  have hw' : (t σ).valᵀ = V.ρ w := by
    rw [← hm,show w.val = u.restrictScalars ℚ from rfl,matrixOf_restrictScalars]
    rw [show σ = (c.autCongr u)⁻¹ by rfl,map_inv]
    rfl
  have eq : i.mapMatrix (U.ρ w) = X.val * (t σ).valᵀ * (X⁻¹).val := by
    rw [hw',g,Matrix.mul_assoc,Units.mul_inv,mul_one]
    rfl
  exact ⟨σ,eq⟩

open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open AutomorphicRepresentation (Fam)
open Upstream
variable {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

section Matrix
variable {K : Type} [Field K]

theorem det_linear_comb (A B : Matrix (Fin 2) (Fin 2) K) (u v : K)
    (ha : A.det = 1) (hb : B.trace = 0) (hab : (A*B).trace = 0) :
    (u • (1 : Matrix (Fin 2) (Fin 2) K) + v • A + B).det =
      u^2 + u*v*A.trace + v^2 + B.det := by
  simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] at *
  norm_num
  linear_combination v^2 * ha + (u + v * (A 0 0 + A 1 1)) * hb - v * hab

theorem det_nonzero_comb (A B : Matrix (Fin 2) (Fin 2) K) (u v : K)
    (hne : B*A ≠ A*B) :
    u • (1 : Matrix (Fin 2) (Fin 2) K) + v • A + B ≠ 0 := by
  intro h
  have he := eq_neg_of_add_eq_zero_right h
  apply hne
  rw [he,neg_mul,mul_neg,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

end Matrix

section Pair
variable {K Ω : Type} [Field K] [Field Ω] (i : K →+* Ω)
    (X : GL (Fin 2) Ω)
    (M N : Matrix (Fin 2) (Fin 2) K)
    (A B : Matrix (Fin 2) (Fin 2) Ω)
    (hM : i.mapMatrix M = X.val * Aᵀ * (X⁻¹).val)
    (hN : i.mapMatrix N = X.val * Bᵀ * (X⁻¹).val)

include hM hN in
theorem transfer_pair :
    i M.trace = A.trace ∧ i M.det = A.det ∧
    i N.trace = B.trace ∧ i N.det = B.det ∧ i (M*N).trace = (A*B).trace ∧
    (N*M ≠ M*N → B*A ≠ A*B) := by
  have hMN : i.mapMatrix (M*N) = X.val * (B*A)ᵀ * (X⁻¹).val := by
    rw [map_mul,hM,hN,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]
  have hNM : i.mapMatrix (N*M) = X.val * (A*B)ᵀ * (X⁻¹).val := by
    rw [map_mul,hM,hN,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]
  have htr (U : Matrix (Fin 2) (Fin 2) K) (V : Matrix (Fin 2) (Fin 2) Ω)
      (h : i.mapMatrix U = X.val * Vᵀ * (X⁻¹).val) : i U.trace = V.trace := by
    rw [AddMonoidHom.map_trace]
    change Matrix.trace (i.mapMatrix U) = _
    rw [h,Matrix.trace_units_conj, Matrix.trace_transpose]
  refine ⟨htr _ _ hM,?_,htr _ _ hN,?_,?_,?_⟩
  · rw [RingHom.map_det,hM,Matrix.det_units_conj,Matrix.det_transpose]
  · rw [RingHom.map_det,hN,Matrix.det_units_conj,Matrix.det_transpose]
  · rw [htr _ _ hMN,Matrix.trace_mul_comm]
  · intro hnc he
    apply hnc
    have he' : i.mapMatrix (N*M) = i.mapMatrix (M*N) := by rw [hNM,hMN,he]
    ext m n
    exact i.injective (congrArg (fun Z => Z m n) he')

end Pair

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.transfer_pair

