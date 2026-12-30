import ESTateAction

/-!
# Comparing central summands in one full Tate realization
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open NumberField Module
open MainClauses.ArithmeticGeometry.AbelGeometry (Comparison)
open scoped Classical
namespace NumberFieldES.GoodReduction
open NumberFieldES.TateAction

variable {k : Type} [Field k] [NumberField k] {P : Pair k ℂ} {ℓ d : ℕ} [Fact ℓ.Prime]

/-- The identity of the underlying variety supplies an invertible intertwiner,
over the base coefficient field, between any two full Tate realizations. -/
theorem tate_change (hc : Comparison k) (U T : Tate ℓ P.A) :
    ∃ B : Matrix (Fin T.N) (Fin U.N) ℚ_[ℓ],
      (∃ C : Matrix (Fin U.N) (Fin T.N) ℚ_[ℓ], C * B = 1) ∧
      (∀ σ, B * (U.ρ σ).val = (T.ρ σ).val * B) ∧
      ∀ (e : P.A.Centre) (M : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]),
        (∀ x, T.p (.ofAdd (M *ᵥ x)) = T.p (.ofAdd x) ≫ e.val) →
        ∃ A : Matrix (Fin U.N) (Fin U.N) ℚ_[ℓ],
          (∀ x, U.p (.ofAdd (A *ᵥ x)) = U.p (.ofAdd x) ≫ e.val) ∧ B * A = M * B := by
  obtain ⟨_, _, h⟩ := hc ℓ
  obtain ⟨B,hB,_⟩ := h P.A P.A U T (𝟙 _) inferInstance
  obtain ⟨C,hC,_⟩ := h P.A P.A T U (𝟙 _) inferInstance
  simp only [Category.comp_id] at hB hC
  have ext (A A' : Matrix (Fin T.N) (Fin U.N) ℚ_[ℓ])
      (he : ∀ x, T.p (.ofAdd (A *ᵥ x)) = T.p (.ofAdd (A' *ᵥ x))) : A = A' := by
    have hbc : B * C = 1 := p_detects T fun x => by
      rw [← mulVec_mulVec, hB, hC, one_mulVec]
    have hca : C * A = C * A' := p_detects U fun x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hC, hC, he]
    simpa only [← Matrix.mul_assoc, hbc, Matrix.one_mul] using congrArg (B * ·) hca
  refine ⟨B, ⟨C, p_detects U fun x => ?_⟩, ?_, ?_⟩
  · rw [← mulVec_mulVec, hC, hB, one_mulVec]
  · intro σ
    apply ext
    intro x
    rw [← mulVec_mulVec, ← mulVec_mulVec,hB]
    apply Over.OverMorphism.ext
    rw [T.gal,U.gal,hB]
  · intro e M hM
    obtain ⟨A,hA,_⟩ := h P.A P.A U U e.val e.property.1
    refine ⟨A,hA,ext _ _ fun x => ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, hB, hM, hB, hA]

/-- Realize a chosen constituent in the specified full module, regardless
of the Tate basis used in its original definition. -/
theorem tate_summand (hc : Comparison k) (T : Tate ℓ P.A)
    {lam : P.E →+* PadicAlgCl ℓ} {t : Rep k ℓ 2}
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t) :
    ∃ j : (Fin d → Fin 2 → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T.N → PadicAlgCl ℓ),
      Function.Injective j ∧
      (∀ σ x, j (fun a => (t σ).val *ᵥ x a) =
        (T.ρ σ).val.map (algebraMap _ _) *ᵥ j x) ∧
      ∀ (e : P.A.Centre) (M : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]),
        (∀ x, T.p (.ofAdd (M *ᵥ x)) = T.p (.ofAdd x) ≫ e.val) →
        ∀ x, M.map (algebraMap _ _) *ᵥ j x = lam (P.toImageField e) • j x := by
  obtain ⟨_,_,U,j,hj,hs,he⟩ := ht
  obtain ⟨B,⟨C,hC⟩,hb,ha⟩ := tate_change hc U T
  let f := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
  let b := (B.map f).mulVecLin
  have hi : Function.LeftInverse (C.map f).mulVecLin b := by
    intro x
    change (C.map f) *ᵥ ((B.map f) *ᵥ x) = x
    rw [mulVec_mulVec, ← Matrix.map_mul,hC,Matrix.map_one _ (map_zero _) (map_one _),one_mulVec]
  refine ⟨b.comp j, hi.injective.comp hj, ?_, ?_⟩
  · intro σ x
    change B.map f *ᵥ j _ = (T.ρ σ).val.map f *ᵥ (B.map f *ᵥ j x)
    rw [hs, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, hb, Matrix.map_mul]
  · intro e M hM x
    obtain ⟨A,hA,heq⟩ := ha e M hM
    have hax := (he (j x)).mp ⟨x,rfl⟩ e A hA
    change M.map f *ᵥ (B.map f *ᵥ j x) = _ • (B.map f *ᵥ j x)
    rw [mulVec_mulVec, ← Matrix.map_mul, ← heq, Matrix.map_mul, ← mulVec_mulVec, hax,
      Matrix.mulVec_smul]

/-- Separate one simultaneous character from a finite set of others.
Only the displayed action on each summand is used. -/
theorem joint_span {F V W ι₀ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    [Fintype ι₀] (j : ι₀ → W →ₗ[F] V) (hinj : ∀ i, Function.Injective (j i))
    (sep : ∀ i k, i ≠ k → ∃ (A : Module.End F V) (a : ι₀ → F),
      a i ≠ a k ∧ ∀ l x, A (j l x) = a l • j l x)
    (hd : Fintype.card ι₀ * finrank F W = finrank F V) :
    Function.Surjective (fun x : ι₀ → W => ∑ i, j i (x i)) := by
  have proj (i : ι₀) (s : Finset ι₀) (hs : i ∉ s) :
      ∃ B : Module.End F V, (∀ x, B (j i x) = j i x) ∧ ∀ k ∈ s, ∀ x, B (j k x) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,fun _ => rfl, by simp⟩
    | @insert k s _ ih =>
      obtain ⟨hik,his⟩ := not_or.mp (mt Finset.mem_insert.mpr hs)
      obtain ⟨B,hi,hz⟩ := ih his
      obtain ⟨A,a,ha,he⟩ := sep i k hik
      let C : Module.End F V := (a i - a k)⁻¹ • (A - a k • LinearMap.id)
      have heq (l) (x) : C (j l x) = (a i - a k)⁻¹ • (a l - a k) • j l x := by
        simp only [C,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,he,sub_smul]
      refine ⟨B.comp C, fun x => ?_, ?_⟩
      · rw [LinearMap.comp_apply,heq,inv_smul_smul₀ (sub_ne_zero.mpr ha),hi]
      · intro l hl x
        rw [LinearMap.comp_apply,heq,map_smul,map_smul]
        rcases Finset.mem_insert.mp hl with rfl | hl
        · simp
        · rw [hz l hl, smul_zero,smul_zero]
  let S : (ι₀ → W) →ₗ[F] V := ∑ i, (j i).comp (LinearMap.proj i)
  have he (x) : S x = ∑ i, j i (x i) := by simp [S]
  have hi : Function.Injective S := by
    apply (injective_iff_map_eq_zero S).mpr
    intro x hx
    rw [he] at hx
    funext i
    obtain ⟨B, hb, hz⟩ := proj i (Finset.univ.erase i) (Finset.notMem_erase _ _)
    have h := congrArg B hx
    rw [map_sum, map_zero, Finset.sum_eq_single i, hb] at h
    · exact hinj i (h.trans (map_zero _).symm)
    · exact fun k hk hki => hz k (Finset.mem_erase.mpr ⟨hki,hk⟩) _
    · simp
  rw [← funext he]
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := S) ?_).mp hi
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact hd

omit [NumberField k] in
theorem centre_distinguishes (i l : P.E →ₐ[ℚ] PadicAlgCl ℓ) (h : i ≠ l) :
    ∃ e : P.A.Centre, i (P.toImageField e) ≠ l (P.toImageField e) := by
  by_contra! he
  apply h
  ext x
  let F := RingHom.eqLocusField i.toRingHom l.toRingHom
  have hle : Subfield.closure (Set.range P.φ) ≤ F.map P.E.subtype := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨e,rfl⟩
    exact ⟨P.toImageField e, he e, rfl⟩
  obtain ⟨y,hy,heq⟩ := hle x.property
  have : y = x := Subtype.ext heq
  subst y
  exact hy

theorem tate_dimension (hdim : topologicalKrullDim P.A.X.left = (d * finrank ℚ P.E : ℕ))
    (T : Tate ℓ P.A) : T.N = 2 * (d * finrank ℚ P.E) := by
  obtain ⟨a,ε,r,ll⟩ := Results.words.2.1.2.2.1
  obtain ⟨g,ψ,D,W⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.1 a ε r ll k).1.2.1 P.A
  have he : g = d * finrank ℚ P.E := by exact_mod_cast W.modular.dimension.symm.trans hdim
  rw [(W.modular.tate ℓ).2 T,he]

variable [NumberField P.E]

/-- Dimension and the distinct central characters make the sum of all the
isotypic embeddings surjective. -/
theorem tate_cover (hc : Comparison k)
    (hdim : topologicalKrullDim P.A.X.left = (d * finrank ℚ P.E : ℕ)) (T : Tate ℓ P.A)
    (j : (P.E →ₐ[ℚ] PadicAlgCl ℓ) →
      (Fin d → Fin 2 → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin T.N → PadicAlgCl ℓ))
    (hinj : ∀ i, Function.Injective (j i))
    (he : ∀ (i : P.E →ₐ[ℚ] PadicAlgCl ℓ) (e : P.A.Centre)
      (M : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]),
      (∀ x, T.p (.ofAdd (M *ᵥ x)) = T.p (.ofAdd x) ≫ e.val) →
      ∀ x, M.map (algebraMap _ _) *ᵥ (j i) x = i (P.toImageField e) • (j i) x) :
    Function.Surjective (fun x : (P.E →ₐ[ℚ] PadicAlgCl ℓ) → Fin d → Fin 2 → PadicAlgCl ℓ =>
      ∑ i, j i (x i)) := by
  apply joint_span j hinj
  · intro i l hil
    obtain ⟨e,he'⟩ := centre_distinguishes i l hil
    obtain ⟨_,_,h⟩ := hc ℓ
    obtain ⟨M,hM,_⟩ := h P.A P.A T T e.val e.property.1
    exact ⟨(M.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).mulVecLin,
      fun f => f (P.toImageField e),he',fun f => he f e M hM⟩
  · rw [AlgHom.card,Module.finrank_pi, Fintype.card_fin,
      Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ, Fintype.card_fin,
      smul_eq_mul,Module.finrank_pi,Fintype.card_fin,tate_dimension hdim T]
    ring


/-- To test equality of two Galois matrices it is enough to test any one
constituent for each embedding of the centre. -/
theorem tate_separates (hdim : topologicalKrullDim P.A.X.left = (d * finrank ℚ P.E : ℕ))
    (T : Tate ℓ P.A) (σ τ : GaloisGroup k)
    (hall : ∀ lam : P.E →+* PadicAlgCl ℓ, ∃ t : Rep k ℓ 2,
      Constituent P.A (fun e => lam (P.toImageField e)) d t ∧ t σ = t τ) :
    T.ρ σ = T.ρ τ := by
  obtain ⟨a,ε,r,ll⟩ := Results.words.2.1.2.2.1
  have hc := (Results.weights_zero_one_iff_abelian_varieties.2.1 a ε r ll k).1.1
  choose t ht hs using fun i : P.E →ₐ[ℚ] PadicAlgCl ℓ => hall i.toRingHom
  choose j hj hact he using fun i => tate_summand hc T (ht i)
  have hsur := tate_cover hc hdim T j hj he
  let f := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
  have h : (T.ρ σ).val.map f = (T.ρ τ).val.map f := by
    apply Matrix.mulVec_injective
    funext y
    obtain ⟨x,rfl⟩ := hsur y
    change ((T.ρ σ).val.map f).mulVecLin (∑ i, j i (x i)) =
      ((T.ρ τ).val.map f).mulVecLin (∑ i, j i (x i))
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← hact, ← hact, hs]
  apply Units.ext
  ext i l
  exact f.injective (congrArg (fun A => A i l) h)

omit [NumberField P.E] in
theorem constituent_follows (T : Tate ℓ P.A) {lam : P.E →+* PadicAlgCl ℓ}
    {t : Rep k ℓ 2} (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (σ τ : GaloisGroup k) (h : T.ρ σ = T.ρ τ) : t σ = t τ := by
  obtain ⟨a,ε,r,ll⟩ := Results.words.2.1.2.2.1
  have hc := (Results.weights_zero_one_iff_abelian_varieties.2.1 a ε r ll k).1.1
  obtain ⟨j,hj,he,_⟩ := tate_summand hc T ht
  apply Units.ext
  apply Matrix.mulVec_injective
  funext x
  let y : Fin d → Fin 2 → PadicAlgCl ℓ := fun _ => x
  have h' := hj (show j (fun i => (t σ).val *ᵥ y i) = j (fun i => (t τ).val *ᵥ y i) by
    rw [he,he,h])
  exact congrFun h' ⟨0,ht.1⟩

/-- For a rational centre each constituent detects the full kernel directly. -/
theorem tate_one_iff (hdim : topologicalKrullDim P.A.X.left = (d * finrank ℚ P.E : ℕ))
    (hE : finrank ℚ P.E = 1) (T : Tate ℓ P.A) {lam : P.E →+* PadicAlgCl ℓ}
    {t : Rep k ℓ 2} (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (σ τ : GaloisGroup k) : T.ρ σ = T.ρ τ ↔ t σ = t τ := by
  refine ⟨constituent_follows T ht σ τ, fun h => tate_separates hdim T σ τ ?_⟩
  intro f
  have he : Fintype.card (P.E →ₐ[ℚ] PadicAlgCl ℓ) = 1 := by rw [AlgHom.card,hE]
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp he
  have hfl : f = lam := congrArg AlgHom.toRingHom ((hi f.toRatAlgHom).trans (hi lam.toRatAlgHom).symm)
  rw [hfl]
  exact ⟨t,ht,h⟩

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.tate_change
#print axioms NumberFieldES.GoodReduction.joint_span
#print axioms NumberFieldES.GoodReduction.tate_cover
#print axioms NumberFieldES.GoodReduction.tate_separates
