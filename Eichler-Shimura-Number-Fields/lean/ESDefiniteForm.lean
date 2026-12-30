import Mathlib

/-! Scalar extension preserves the pairing, adjunction and similitudes. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Matrix LinearMap
namespace NumberFieldES.Definite

theorem extend_form {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (b : LinearMap.BilinForm K (Fin n → K)) (ha : b.IsAlt) (hn : b.Nondegenerate) :
    ∃ B : LinearMap.BilinForm L (Fin n → L),
      (∀ x y, B x y = - B y x) ∧ (∀ y, (∀ x, B x y = 0) → y = 0) ∧
      (∀ A C : Matrix (Fin n) (Fin n) K, (∀ x y, b (A *ᵥ x) y = b x (C *ᵥ y)) →
        ∀ x y, B (A.map (algebraMap K L) *ᵥ x) y = B x (C.map (algebraMap K L) *ᵥ y)) ∧
      (∀ (A : Matrix (Fin n) (Fin n) K) (c : K),
        (∀ x y, b (A *ᵥ x) (A *ᵥ y) = c * b x y) → ∀ x y,
        B (A.map (algebraMap K L) *ᵥ x) (A.map (algebraMap K L) *ᵥ y) = algebraMap K L c * B x y) := by
  let f := algebraMap K L
  let B : LinearMap.BilinForm L (Fin n → L) := (b.toMatrix'.map f).toBilin'
  have hB : B.toMatrix' = b.toMatrix'.map f := LinearMap.BilinForm.toMatrix'_toBilin' _
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · have hb : B = - B.flip := by
      apply LinearMap.BilinForm.toMatrix'.injective
      ext i j
      rw [hB,LinearMap.BilinForm.toMatrix'_apply]
      change f (b (Pi.single i 1) (Pi.single j 1)) = - B (Pi.single j 1) (Pi.single i 1)
      rw [← LinearMap.BilinForm.toMatrix'_apply B, hB, Matrix.map_apply, LinearMap.BilinForm.toMatrix'_apply,
        ← map_neg,ha.neg_eq]
    exact fun x y => congrArg (fun D : LinearMap.BilinForm L (Fin n → L) => D x y) hb
  · have h : B.Nondegenerate := by
      apply LinearMap.BilinForm.nondegenerate_toMatrix'_iff.mp
      rw [hB, Matrix.nondegenerate_iff_det_ne_zero]
      change (f.mapMatrix b.toMatrix').det ≠ 0
      rw [← f.map_det]
      exact (map_ne_zero_iff f f.injective).mpr
        (Matrix.nondegenerate_iff_det_ne_zero.mp hn.toMatrix')
    exact h.2
  · intro A C h
    have he : b.compLeft A.toLin' = b.compRight C.toLin' :=
      LinearMap.ext fun x => LinearMap.ext fun y => h x y
    have hm := congrArg LinearMap.BilinForm.toMatrix' he
    rw [LinearMap.BilinForm.toMatrix'_compLeft, LinearMap.BilinForm.toMatrix'_compRight,
      toMatrix'_toLin',toMatrix'_toLin'] at hm
    have h' : B.compLeft (A.map f).toLin' = B.compRight (C.map f).toLin' := by
      apply LinearMap.BilinForm.toMatrix'.injective
      rw [LinearMap.BilinForm.toMatrix'_compLeft, LinearMap.BilinForm.toMatrix'_compRight,
        toMatrix'_toLin', toMatrix'_toLin',hB,← Matrix.map_mul]
      have hfm := congrArg (fun M => Matrix.map M f) hm
      rw [Matrix.map_mul] at hfm
      exact hfm
    exact fun x y => congrArg (fun D : LinearMap.BilinForm L (Fin n → L) => D x y) h'
  · intro A c h
    have he : b.comp A.toLin' A.toLin' = c • b :=
      LinearMap.ext fun x => LinearMap.ext fun y => h x y
    have hm := congrArg LinearMap.BilinForm.toMatrix' he
    rw [LinearMap.BilinForm.toMatrix'_comp, toMatrix'_toLin', map_smul] at hm
    have h' : B.comp (A.map f).toLin' (A.map f).toLin' = f c • B := by
      apply LinearMap.BilinForm.toMatrix'.injective
      rw [LinearMap.BilinForm.toMatrix'_comp, toMatrix'_toLin', map_smul,hB]
      have hfm := congrArg (fun M => Matrix.map M f) hm
      rw [Matrix.map_mul,Matrix.map_mul] at hfm
      refine hfm.trans ?_
      ext i j
      simp
    exact fun x y => congrArg (fun D : LinearMap.BilinForm L (Fin n → L) => D x y) h'

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.extend_form
