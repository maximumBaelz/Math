import ESTateCut
import ESTateAction
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open NumberField Module
open MainClauses.ArithmeticGeometry.AbelGeometry (Comparison)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open NumberFieldES.Lie
variable {k : Type} [Field k] [NumberField k] {P : Pair k ℂ} {ℓ : ℕ} [Fact ℓ.Prime]
    (L : Type) [Field L] [CharZero L] [Algebra P.E L] [Algebra ℚ_[ℓ] L]

private def center (e : P.A.Centre) : EndZ P := ⟨e.val, e.property.1⟩

section Restriction
variable {N : ℕ} (A : RawAction P (Matrix (Fin N) (Fin N) ℚ_[ℓ]))
  (H : Matrix (Fin N) (Fin N) ℚ_[ℓ])

private abbrev mat (f : EndZ P) := (A.act f).map (algebraMap ℚ_[ℓ] L)

private abbrev eig := cut (fun e => mat L A (center e))
  (fun e => algebraMap P.E L (P.toImageField e)) (H.map (algebraMap ℚ_[ℓ] L))

omit [NumberField k] [CharZero L] in
private theorem stable (hm : ∀ f, A.act f * H = H * A.act f)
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
    unfold mat
    rw [← Matrix.map_mul, ← hm, Matrix.map_mul, ← mulVec_mulVec, hx.1]
  · intro e
    rw [mulVec_mulVec]
    unfold mat
    rw [← Matrix.map_mul, hcc e, Matrix.map_mul, ← mulVec_mulVec]
    change _ *ᵥ (mat L A (center e) *ᵥ x) = _
    rw [hx.2 e, mulVec_smul]

private def integral (hm : ∀ f, A.act f * H = H * A.act f) :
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

/-- A nonidentity element fixing a nonzero vector in one Tate constituent
forces splitting over every coefficient field containing both ℚ_ℓ and E. -/
theorem split_fixed [NumberField P.E] (hc : Comparison k) (M : RationalModel P D) (hi : P.Index 2)
    (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => algebraMap L (PadicAlgCl ℓ) (algebraMap P.E L
       (P.toImageField e))) 2 t)
    (σ : GaloisGroup k) (hn : (t σ).val ≠ 1) (x : Fin 2 → PadicAlgCl ℓ)
    (hx : x ≠ 0) (hs : (t σ).val *ᵥ x = x) :
    Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) := by
  obtain ⟨_, _, T, j, hj, he, ha⟩ := ht
  obtain ⟨A,hA,hm⟩ := raw T hc
  let H := (T.ρ σ).val
  let a := fun e => mat L A (center e)
  let c := fun e => algebraMap P.E L (P.toImageField e)
  let B := H.map (algebraMap ℚ_[ℓ] L)
  have em (X : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]) :
      (X.map (algebraMap ℚ_[ℓ] L)).map (algebraMap L (PadicAlgCl ℓ)) =
      X.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
    ext i j
    exact (IsScalarTower.algebraMap_apply _ L _ _).symm
  have h1 (y) : j (fun i => (t σ).val *ᵥ y i) =
      B.map (algebraMap L (PadicAlgCl ℓ)) *ᵥ j y := by
    rw [he, em]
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
  let : Nontrivial (eig L A H) := cut_nontrivial a c B _ hy hy' ((h2 _).mp ⟨_, rfl⟩)
  have hle : finrank L (eig L A H) ≤ 2 := cut_bound a c B _ _ hj h1 h2 hn
  let : Algebra.IsCentral P.E D := M.central
  obtain ⟨ρ,_⟩ := IntegralAction.rational M (integral L A H fun e => hm e σ) hi
  exact split_over (M.relative_rank hi) hle ρ

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.split_fixed
