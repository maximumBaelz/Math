import ESWeilPeriod
/-! A two-dimensional determinant criterion for a crystalline period. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Module Matrix PadicHodge
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent

section Matrix
variable {F : Type} [Field F] {A N : Matrix (Fin 2) (Fin 2) F}

lemma adjugate_of_trace (h : N.trace = 0) : adjugate N = -N := by
  rw [trace_fin_two] at h
  rw [adjugate_fin_two]
  have he := eq_neg_of_add_eq_zero_left h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he]

lemma square_image {c : F} (hc : c ≠ 1) (hn : IsNilpotent N)
    (hr : c • (N * A) = A * N) : A^2 * N = (c * A.det) • N := by
  have ht : N.trace = 0 :=
    isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hn)
  have hta : (N*A).trace = 0 := by
    have hh := congrArg Matrix.trace hr
    rw [trace_smul, smul_eq_mul, trace_mul_comm A N] at hh
    apply (mul_eq_zero.mp (show (c-1) * (N*A).trace = 0 by
      rw [sub_mul,hh,one_mul,sub_self])).resolve_left
    exact sub_ne_zero.mpr hc
  have he := adjugate_of_trace hta
  rw [adjugate_mul_distrib,adjugate_of_trace ht,mul_neg,neg_inj] at he
  rw [pow_two,mul_assoc,← hr,mul_smul_comm,← he,← mul_assoc,mul_adjugate,
    smul_mul_assoc,one_mul,smul_smul]

theorem finite_line {c : F} (hc : c ≠ 1) (hn : IsNilpotent N) (hn0 : N ≠ 0)
    (hr : c • (N * A) = A * N) {m : ℕ} (hm : (c * A.det)^m = 1) :
    ∃ y : Fin 2 → F, y ≠ 0 ∧ N *ᵥ y = 0 ∧ A^(2*m) *ᵥ y = y := by
  have hx : ∃ x : Fin 2 → F, N *ᵥ x ≠ 0 := by
    by_contra! hh
    exact hn0 (Matrix.mulVec_injective (by funext x; rw [hh,zero_mulVec]))
  obtain ⟨x,hx⟩ := hx
  have hsq : N^2 = 0 := by
    have hnl : IsNilpotent (Matrix.toLinAlgEquiv' N) := hn.map Matrix.toLinAlgEquiv'
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow,map_zero]
    simpa [hnl.charpoly_eq_X_pow_finrank] using (Matrix.toLinAlgEquiv' N).aeval_self_charpoly
  have hpow (k : ℕ) : (A^2)^k * N = (c * A.det)^k • N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_assoc,square_image hc hn hr,mul_smul_comm,ih,smul_smul,pow_succ']
  refine ⟨_,hx,?_,?_⟩
  · rw [Matrix.mulVec_mulVec,←pow_two,hsq,zero_mulVec]
  · rw [Matrix.mulVec_mulVec,pow_mul,hpow,hm,one_smul]

end Matrix

variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p}
    {ρ : Γ p → GL (Fin 2) (Qp p)}
    {r : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} {N : Matrix (Fin 2) (Fin 2) (Qp p)}

theorem period_of_det (hr : IsRep K ρ) (hw : IsFontaineWeilDeligne K ρ r N)
    (hn : N ≠ 0) (hd : ∀ g ∈ K.fixingSubgroup, ∀ f : ℕ, 0 < f → HasDegree g f 0 →
      ∃ m : ℕ, 0 < m ∧ ((p : Qp p)^f * (r g).det)^m = 1) :
    ∃ L, IsSplitting K ρ L ∧ ∃ d ∈ FontaineDst L ρ, d ≠ 0 ∧ mono p (Qp p) 2 d = 0 ∧
      semistableFrobenius p (Qp p) 2 d = d := by
  obtain ⟨g₀,hg₀⟩ := (Results.periodRings.1 p).2.2.2.2.1.frobenius.1
  obtain ⟨f,hf,hfix⟩ := power_fixes hr.finite g₀
  have hg : HasDegree (g₀^f) f 0 := by simpa using degree_pow hg₀ f
  obtain ⟨m,hm,he⟩ := hd _ hfix _ hf hg
  have laws := (Results.periodRings.2 p 2 K ρ hr).2.2.1.laws r N hw
  have hrel := (laws.2.2 _ hfix _ _ hg).1
  rw [pow_zero,one_smul] at hrel
  have hc : (p : Qp p)^f ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ (Fact.out : p.Prime).one_lt hf.ne').ne'
  exact period_of_orbit hr hw ⟨_,hfix,f,2*m,hf,hg,Nat.mul_pos (by decide) hm,
    finite_line hc laws.1 hn hrel he⟩

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.square_image
#print axioms NumberFieldES.PhiDescent.finite_line
#print axioms NumberFieldES.PhiDescent.period_of_det
