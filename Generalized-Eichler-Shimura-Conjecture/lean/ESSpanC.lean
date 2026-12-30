import ESTateFixed
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open NumberField Module
open MainClauses.ArithmeticGeometry.AbelGeometry (Comparison)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction.Span
open NumberFieldES.Lie
variable {k : Type} [Field k] [NumberField k] {P : Pair k ℂ} {ℓ : ℕ} [Fact ℓ.Prime]
    (L : Type) [Field L] [CharZero L] [Algebra P.E L] [Algebra ℚ_[ℓ] L]

private def center (e : P.A.Centre) : EndZ P := ⟨e.val, e.property.1⟩

section Restriction
variable {N : ℕ} (A : RawAction P (Matrix (Fin N) (Fin N) ℚ_[ℓ]))
  (H : Matrix (Fin N) (Fin N) L)

private abbrev mat (f : EndZ P) := (A.act f).map (algebraMap ℚ_[ℓ] L)

private abbrev eig := cut (fun e => mat L A (center e))
  (fun e => algebraMap P.E L (P.toImageField e)) H

omit [NumberField k] [CharZero L] in
private theorem stable (hm : ∀ f, mat L A f * H = H * mat L A f)
    (f : EndZ P) (x : Fin N → L) (hx : x ∈ eig L A H) :
    mat L A f *ᵥ x ∈ eig L A H := by
  have hcc (e : P.A.Centre) : A.act (center e) * A.act f = A.act f * A.act (center e) := by
    let : IsMonHom f.val := f.property
    let : IsMonHom e.val := e.property.1
    let u : EndZ P := ⟨f.val ≫ e.val, inferInstance⟩
    exact (A.mul (center e) f u rfl).symm.trans (A.mul f (center e) u
      (e.property.2 f.val f.property).symm)
  constructor
  · rw [mulVec_mulVec]
    rw [← hm, ← mulVec_mulVec, hx.1]
  · intro e
    rw [mulVec_mulVec]
    unfold mat
    rw [← Matrix.map_mul, hcc e, Matrix.map_mul, ← mulVec_mulVec]
    change _ *ᵥ (mat L A (center e) *ᵥ x) = _
    rw [hx.2 e, mulVec_smul]

private def integral (hm : ∀ f, mat L A f * H = H * mat L A f) :
    IntegralAction P (Module.End L (eig L A H)) where
  act f := (mat L A f).mulVecLin.restrict (stable L A H hm f)
  one f e := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change mat L A f *ᵥ x.val = x.val
    rw [mat, A.one f e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  add f g u e := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change mat L A u *ᵥ x.val = mat L A f *ᵥ x.val + mat L A g *ᵥ x.val
    rw [mat, A.add f g u e, Matrix.map_add _ (map_add _), add_mulVec]
  mul f g u e := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change mat L A u *ᵥ x.val = mat L A f *ᵥ mat L A g *ᵥ x.val
    rw [mat, A.mul f g u e, Matrix.map_mul, mulVec_mulVec]
  ctr e := by
    rw [IsScalarTower.algebraMap_apply P.E L (Module.End L (eig L A H))]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact x.property.2 e

end Restriction

variable {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    [Algebra L (PadicAlgCl ℓ)] [IsScalarTower ℚ_[ℓ] L (PadicAlgCl ℓ)]

/-- Any singular nonzero matrix in the L-span of an actual constituent splits
the multiplication algebra. This includes linear combinations of elements of
arbitrary decomposition or inertia subgroups. -/
theorem split_singular [NumberField P.E] (hc : Comparison k) (M : RationalModel P D) (hi : P.Index 2)
    (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => algebraMap L (PadicAlgCl ℓ) (algebraMap P.E L
       (P.toImageField e))) 2 t)
    (X : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))
    (hX : X ∈ Submodule.span L (Set.range fun σ => (t σ).val))
    (hne : X ≠ 0) (hdet : X.det = 0) :
    Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) := by
  obtain ⟨_, _, T, j, hj, he, ha⟩ := ht
  obtain ⟨A,hA,hm⟩ := raw T hc
  let a := fun e => mat L A (center e)
  let c := fun e => algebraMap P.E L (P.toImageField e)
  have em (X : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]) :
      (X.map (algebraMap ℚ_[ℓ] L)).map (algebraMap L (PadicAlgCl ℓ)) =
      X.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
    ext i j
    exact (IsScalarTower.algebraMap_apply _ L _ _).symm
  obtain ⟨x,hx,hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hn : X + 1 ≠ 1 := fun heq => hne (add_eq_right.mp heq)
  have hs : (X+1) *ᵥ x = x := by rw [add_mulVec,hx',one_mulVec,zero_add]
  have hX' : X + 1 ∈ Submodule.span L (Set.range fun σ => (t σ).val) := by
    refine Submodule.add_mem _ hX (Submodule.subset_span ?_)
    exact ⟨1, by simp⟩
  have lift : ∃ B : Matrix (Fin T.N) (Fin T.N) L,
      (∀ f, mat L A f * B = B * mat L A f) ∧
      ∀ y, j (fun i => (X+1) *ᵥ y i) = B.map (algebraMap L (PadicAlgCl ℓ)) *ᵥ j y := by
    generalize hk : X + 1 = Z at hX' ⊢
    clear hk
    induction hX' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨σ,rfl⟩ := hz
      refine ⟨(T.ρ σ).val.map (algebraMap ℚ_[ℓ] L), ?_, ?_⟩
      · intro f
        unfold mat
        rw [← Matrix.map_mul,hm f σ,Matrix.map_mul]
      · intro y
        rw [he,em]
    | zero =>
      refine ⟨0, by simp, fun y => ?_⟩
      simp
      exact map_zero j
    | add x y _ _ px py =>
      obtain ⟨A,hA,eA⟩ := px
      obtain ⟨B,hB,eB⟩ := py
      refine ⟨A+B,fun f => by rw [mul_add,add_mul,hA,hB],fun y' => ?_⟩
      rw [Matrix.map_add _ (map_add _), add_mulVec, ← eA, ← eB, ← map_add]
      exact congrArg j (funext fun i => add_mulVec _ _ _)
    | smul c z _ p =>
      obtain ⟨B,hB,eB⟩ := p
      refine ⟨c • B,fun f => by rw [Matrix.mul_smul,Matrix.smul_mul,hB],fun y' => ?_⟩
      have sm : (c • B).map (algebraMap L (PadicAlgCl ℓ)) =
          algebraMap L (PadicAlgCl ℓ) c • B.map (algebraMap L (PadicAlgCl ℓ)) := by
        ext i l
        exact map_mul (algebraMap L (PadicAlgCl ℓ)) c (B i l)
      rw [sm,smul_mulVec,← eB,← map_smul]
      apply congrArg j
      funext i
      rw [smul_mulVec, Pi.smul_apply]
      ext l
      rw [Pi.smul_apply,Pi.smul_apply,Algebra.smul_def,smul_eq_mul]
  obtain ⟨B,hB,h1⟩ := lift
  have h2 (y) : y ∈ Set.range j ↔ ∀ e, (a e).map (algebraMap L (PadicAlgCl ℓ)) *ᵥ y =
      algebraMap L (PadicAlgCl ℓ) (c e) • y := by
    rw [ha]
    constructor
    · intro hy e
      rw [em]
      exact hy _ _ (hA (center e))
    · intro hy e X hX
      rw [show X = A.act (center e) from p_detects T fun x =>
        (hX x).trans (hA (center e) x).symm]
      have h := hy e
      rw [em] at h
      exact h
  let y : Fin 2 → Fin 2 → PadicAlgCl ℓ := fun _ => x
  have hy : j y ≠ 0 := fun h => hx (congrFun (hj (h.trans (map_zero j).symm)) 0)
  have hy' : B.map (algebraMap L (PadicAlgCl ℓ)) *ᵥ j y = j y := by
    rw [← h1]
    exact congrArg j (funext fun _ => hs)
  let : Nontrivial (eig L A B) := cut_nontrivial a c B _ hy hy' ((h2 _).mp ⟨_, rfl⟩)
  have hle : finrank L (eig L A B) ≤ 2 := cut_bound a c B _ _ hj h1 h2 hn
  let : Algebra.IsCentral P.E D := M.central
  obtain ⟨ρ,_⟩ := IntegralAction.rational M (integral L A B hB) hi
  exact split_over (M.relative_rank hi) hle ρ

/-- A trace-zero matrix with split characteristic polynomial in a constituent
is impossible at a nonsplit coefficient place. -/
theorem split_trace [NumberField P.E] (hc : Comparison k) (M : RationalModel P D) (hi : P.Index 2)
    (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => algebraMap L (PadicAlgCl ℓ) (algebraMap P.E L
       (P.toImageField e))) 2 t)
    (σ : GaloisGroup k) (hz : (t σ).val.trace = 0)
    (c : L) (hs : (algebraMap L (PadicAlgCl ℓ) c)^2 = -(t σ).val.det) :
    Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) := by
  let A := (t σ).val
  let α := algebraMap L (PadicAlgCl ℓ) c
  have hα : α ≠ 0 := by
    intro he
    change α ^ 2 = -A.det at hs
    rw [he,zero_pow (by decide), eq_neg_iff_add_eq_zero, zero_add] at hs
    exact (Units.ne_zero (t σ).det) hs
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) ∈
      Submodule.span L (Set.range fun τ => (t τ).val) := Submodule.subset_span ⟨1, by simp⟩
  have htA : A 0 0 + A 1 1 = 0 := by simpa [A,Matrix.trace,Fin.sum_univ_two] using hz
  have hc1 : c • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = α • 1 := by
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,Algebra.smul_def,smul_eq_mul]
  refine split_singular L hc M hi t ht (A - c • 1)
    (Submodule.sub_mem _ (Submodule.subset_span ⟨σ,rfl⟩) (Submodule.smul_mem _ _ h1)) ?_ ?_
  · rw [hc1]
    intro heq
    rw [sub_eq_zero.mp heq] at htA
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at htA
    exact hα (by linear_combination (1/2 : PadicAlgCl ℓ) * htA)
  · rw [hc1]
    change α ^ 2 = -A.det at hs
    rw [Matrix.det_fin_two] at hs ⊢
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    norm_num
    linear_combination hs - α * htA

end NumberFieldES.TateAction.Span
#print axioms NumberFieldES.TateAction.Span.split_singular
#print axioms NumberFieldES.TateAction.Span.split_trace

