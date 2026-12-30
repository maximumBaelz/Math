import Challenge
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open TensorProduct Matrix PadicHodge
open MainClauses.ArithmeticGeometry.Ring
namespace NumberFieldES.Period
section Base
variable {R A B C D H E : Type} [CommRing R] [Field E] [Algebra R E] [Module.Flat R E]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    [AddCommGroup H] [Module R H]

theorem lift_ker (f : A →ₗ[R] B) (y : E ⊗[R] A) (hy : f.baseChange E y = 0) :
    ∃ z : E ⊗[R] LinearMap.ker f, (LinearMap.ker f).subtype.baseChange E z = y := by
  have h : y ∈ LinearMap.ker (AlgebraTensorModule.lTensor E E f) := hy
  rw [Module.Flat.ker_lTensor_eq] at h
  exact h

theorem lift_one (f : A →ₗ[R] B) (g : A →ₗ[R] C) (h : ∀ a, f a = 0 → g a = 0)
    (y : E ⊗[R] A) (hy : f.baseChange E y = 0) : g.baseChange E y = 0 := by
  obtain ⟨z, rfl⟩ := lift_ker f y hy
  have hg : g.comp (LinearMap.ker f).subtype = 0 := by
    ext x
    exact h x.val x.property
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg]
  simp

theorem lift_two (f : A →ₗ[R] B) (g : A →ₗ[R] C) (h : A →ₗ[R] D)
    (hc : ∀ a, f a = 0 → g a = 0 → h a = 0)
    (y : E ⊗[R] A) (hf : f.baseChange E y = 0) (hg : g.baseChange E y = 0) :
    h.baseChange E y = 0 := by
  obtain ⟨z, rfl⟩ := lift_ker f y hf
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp] at hg ⊢
  exact lift_one _ _ (fun a => hc a.val a.property) z hg

theorem lift_three (f : A →ₗ[R] B) (g : A →ₗ[R] C) (h : A →ₗ[R] D) (i : A →ₗ[R] H)
    (hc : ∀ a, f a = 0 → g a = 0 → h a = 0 → i a = 0)
    (y : E ⊗[R] A) (hf : f.baseChange E y = 0) (hg : g.baseChange E y = 0)
    (hh : h.baseChange E y = 0) : i.baseChange E y = 0 := by
  obtain ⟨z, rfl⟩ := lift_ker f y hf
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp] at hg hh ⊢
  exact lift_two _ _ _ (fun a => hc a.val a.property) z hg hh

omit [Module.Flat R E] in
theorem quotient_zero (U : Submodule R A) (y : E ⊗[R] A) (hy : y ∈ U.baseChange E) :
    U.mkQ.baseChange E y = 0 := by
  obtain ⟨z,rfl⟩ := hy
  have H : U.mkQ.comp U.subtype = 0 := by
    ext a
    exact (Submodule.Quotient.mk_eq_zero U).mpr a.property
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, H]
  simp
end Base

variable {p : ℕ} [Fact p.Prime]
theorem scalar_fixed (laws : Laws p) (cr : Crystalline p) (reg : Regular p) (g : Γ p)
    (x : Bst p) (hm : BstMonodromy x = 0) (hf : φS x = x)
    (hd : semistableRingToDeRhamRing p x ∈ deRhamFiltration p 0) : σS g x = x := by
  obtain ⟨y,rfl⟩ := (laws.mono_exact.2.1 _).mp hm
  have hy : φB y = y := by
    apply laws.mono_exact.1
    change φS (Polynomial.C y) = _ at hf
    change Polynomial.eval₂ ((IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)).comp φB).toRingHom ((p : Bst p) * Polynomial.X) (Polynomial.C y) = _ at hf
    rw [Polynomial.eval₂_C] at hf
    exact hf
  change semistableRingToDeRhamRing p (crisToSt p y) ∈ _ at hd
  change σS g (crisToSt p y) = crisToSt p y
  rw [laws.toDeRham_cris.2] at hd
  obtain ⟨a, ha⟩ := (cr.fundamental.1 _).mp ⟨⟨y,hy,rfl⟩,hd⟩
  apply reg.1
  rw [laws.toDeRham_act, laws.toDeRham_cris.2, ha, laws.action_deRham.2.2, g.commutes]

theorem tensor_fixed (laws : Laws p) (cr : Crystalline p) (reg : Regular p) (g : Γ p)
    (x : Qp p ⊗[ℤ_[p]] Bst p) (hm : BstMonodromy.baseChange (Qp p) x = 0)
    (hf : φS.toLinearMap.baseChange (Qp p) x = x)
    (hd : (semistableRingToDeRhamRing p).toLinearMap.baseChange (Qp p) x ∈
      (deRhamFiltration p 0).baseChange (Qp p)) :
    (σS g).toLinearMap.baseChange (Qp p) x = x := by
  let : Module.Flat ℤ_[p] (Qp p) := Module.Flat.trans ℤ_[p] ℚ_[p] (Qp p)
  let f := BstMonodromy (p := p)
  let a := (φS (p := p)).toLinearMap - LinearMap.id
  let b := (deRhamFiltration p 0).mkQ.comp (semistableRingToDeRhamRing p).toLinearMap
  let c := (σS g).toLinearMap - LinearMap.id
  have aux (y : Bst p) (h1 : f y = 0) (h2 : a y = 0) (h3 : b y = 0) : c y = 0 := by
    apply sub_eq_zero.mpr
    apply scalar_fixed laws cr reg g y h1 (sub_eq_zero.mp h2)
    exact (Submodule.Quotient.mk_eq_zero _).mp h3
  have ha : a.baseChange (Qp p) x = 0 := by
    simp [a, hf]
  have hb : b.baseChange (Qp p) x = 0 := by
    unfold b
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact quotient_zero _ _ hd
  have hc := lift_three _ _ _ _ aux x hm ha hb
  simpa [c, sub_eq_zero] using hc

variable {K : PadicCoeffField p} {n : ℕ} {ρ : Γ p → GL (Fin n) (Qp p)}
theorem fixed_vector (laws : Laws p) (cr : Crystalline p) (reg : Regular p)
    (d : Fin n → Qp p ⊗[ℤ_[p]] Bst p) (hd : d ∈ FontaineDst K ρ) (hne : d ≠ 0)
    (hm : mono p (Qp p) n d = 0) (hf : semistableFrobenius p (Qp p) n d = d)
    (ht : semistableToDeRham p (Qp p) n d ∈ DeRhamFiltrationTensor p (Qp p) n 0) :
    ∃ x : Fin n → Qp p, x ≠ 0 ∧ ∀ g ∈ K.fixingSubgroup, (ρ g).val *ᵥ x = x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  change d j ≠ 0 at hj
  obtain ⟨F,hF⟩ := Module.Projective.exists_dual_eq_one (Qp p) hj
  refine ⟨fun i => F (d i), fun h => one_ne_zero (hF.symm.trans (congrFun h j)), ?_⟩
  intro g hg
  have hσ : onPeriods (Qp p) n (σS g).toLinearMap d = d := by
    funext i
    exact tensor_fixed laws cr reg g _ (congrFun hm i) (congrFun hf i)
      (ht i (Set.mem_univ i))
  have h : diagonalAction σS ρ g d = d :=
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hd g) hg)
  unfold diagonalAction at h
  rw [LinearMap.comp_apply, hσ] at h
  change ((ρ g).val.map (algebraMap (Qp p) _)) *ᵥ d = d at h
  funext i
  have hh := congrArg F (congrFun h i)
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, ← Algebra.smul_def,
    map_smul, smul_eq_mul] using hh

theorem crystalline_of_trivial (adm : Admissibility K ρ)
    (htriv : ∀ g ∈ K.fixingSubgroup, ρ g = 1) : IsCrystalline K ρ := by
  apply adm.crystalline.1.mpr
  let T := Qp p ⊗[ℤ_[p]] Bcris p
  apply top_unique
  rw [← (Pi.basisFun T (Fin n)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  refine Submodule.subset_span (show Pi.single i (1 : T) ∈ Dcris K ρ from ?_)
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun hg => ?_
  apply LinearMap.mem_eqLocus.mpr
  unfold diagonalAction
  rw [htriv g hg, LinearMap.comp_apply]
  change ((1 : Matrix (Fin n) (Fin n) (Qp p)).map (algebraMap (Qp p) T)) *ᵥ _ = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  funext j
  change (σB g).toLinearMap.baseChange (Qp p) ((Pi.single i (1 : T) : Fin n → T) j) = (Pi.single i (1 : T) : Fin n → T) j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    change (σB g).toLinearMap.baseChange (Qp p) ((1 : Qp p) ⊗ₜ[ℤ_[p]] (1 : Bcris p)) = _
    rw [LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, map_one] <;> rfl
  · rw [Pi.single_eq_of_ne h, map_zero]

theorem nonidentity {L : PadicCoeffField p} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} {τ : Γ p}
    {b : (Fin n → Qp p) →ₗ[Qp p] Fin n → Qp p ⊗[ℤ_[p]] Bst p}
    (functors : Functors) (hs : IsSplitting K ρ L)
    (hw : IsFontaineWeilDeligneWith K ρ r N L τ b) (hn : N ≠ 0) :
    ∃ g ∈ L.fixingSubgroup, (ρ g).val ≠ 1 := by
  by_contra! h
  have htriv (g) (hg : g ∈ L.fixingSubgroup) : ρ g = 1 := Units.ext (h g hg)
  have hrep : IsRep L ρ := by
    refine ⟨hs.finite, ?_, ?_⟩
    · intro a ha b hb
      rw [htriv a ha, htriv b hb, htriv _ (L.fixingSubgroup.mul_mem ha hb), one_mul]
    · exact continuousOn_const.congr h
  have adm := (functors p n L ρ hrep).1
  have hker := (adm.crystalline.2.2.mp (crystalline_of_trivial adm htriv)).2
  apply hn
  apply Matrix.mulVec_injective
  funext x
  have hb : b x ∈ stPart L ρ τ := hw.range_eq ▸ (LinearMap.mem_range_self _ _)
  apply hw.injective
  rw [← hw.mono_eq, zero_mulVec, map_zero]
  exact hker hb.1
end NumberFieldES.Period
#print axioms NumberFieldES.Period.fixed_vector
#print axioms NumberFieldES.Period.nonidentity
