import Transversal

/-!
# Evaluation at the active roots

The coefficient matrix has rational columns. The row permutation group
carries the algebraic evaluations to all roots of a common minimal polynomial.
-/
noncomputable section
open Matrix
open scoped Classical

namespace OrbitRanks
variable {F K : Type*} [Field F] [Field K] {d k r : ℕ}

theorem rank_after_injection (A : Matrix (Fin d) (Fin r) F)
    (D : Matrix (Fin r) (Fin k) F) (ha : LinearIndependent F A.col) :
    (A * D).rank = D.rank := by
  have hinj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff.mpr ha
  rw [Matrix.rank, Matrix.rank, mulVecLin_mul, LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective A.mulVecLin hinj _).finrank_eq]

variable [Algebra F K]

/-- Eigenspace coordinates of the logarithms in the chosen differential basis. -/
def spectral (B : Matrix (Fin d) (Fin d) F) (u : Fin d → K)
    (D : Matrix (Fin d) (Fin k) F) : Matrix (Fin d) (Fin k) K :=
  B.map (algebraMap F K) * (diagonal u * D.map (algebraMap F K))

theorem spectral_rank {B : Matrix (Fin d) (Fin d) F} {u : Fin d → K}
    (D : Matrix (Fin d) (Fin k) F) (hB : B.det ≠ 0) (hu : LinearIndependent F u) :
    (spectral B u D).rank = D.rank := by
  have hB' : (B.map (algebraMap F K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero (algebraMap F K)).mpr hB
  have hu' : (diagonal u).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ => hu.ne_zero i
  rw [spectral, rank_mul_eq_right_of_det_ne_zero _ _ hB',
    rank_mul_eq_right_of_det_ne_zero _ _ hu', rank_base_change]

/-- If we allow all F-linear maps on the entries, the largest possible rank
is precisely the evaluation rank on the occurring rows. -/
theorem algebraic_maximum {B : Matrix (Fin d) (Fin d) F} {u : Fin d → K}
    (D : Matrix (Fin d) (Fin k) F) (hB : B.det ≠ 0) (hu : LinearIndependent F u) :
    IsGreatest (Set.range fun f : K →ₗ[F] K => ((spectral B u D).map f).rank) D.rank := by
  refine ⟨⟨LinearMap.id, ?_⟩, ?_⟩
  · simpa using spectral_rank D hB hu
  · rintro _ ⟨f,rfl⟩
    have eq : (spectral B u D).map f = spectral B (f ∘ u) D := by
      ext i j
      unfold spectral
      rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [diagonal_mul, Matrix.map_apply, Function.comp_apply]
      rw [mul_comm (u a), ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul,
        Algebra.smul_def, Algebra.smul_def, mul_comm (f (u a))]
    dsimp only
    rw [eq, spectral]
    exact (rank_mul_le_right _ _).trans ((rank_mul_le_right _ _).trans
      (rank_base_change D (algebraMap F K)).le)

variable [CharZero F] [CharZero K]

omit [CharZero F] in
theorem pairing_spectral (C : Matrix (Fin d) (Fin k) ℚ)
    (B : Matrix (Fin d) (Fin d) F) (u : Fin d → K)
    (D : Matrix (Fin d) (Fin k) F) :
    pairing C (spectral B u D) = ∑ i, atom C (fun a => B a i) (D i) • u i := by
  have entry (a : Fin d) (j : Fin k) : spectral B u D a j =
      ∑ i, algebraMap F K (B a i) * (u i * algebraMap F K (D i j)) := by
    unfold spectral
    rw [Matrix.mul_apply]
    simp only [diagonal_mul, Matrix.map_apply]
  simp only [pairing, entry, atom, Algebra.smul_def, map_sum, map_mul, map_ratCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [interchange]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem spectral_theorem {B : Matrix (Fin d) (Fin d) F} {u : Fin d → K}
    (W : Matrix (Fin r) (Fin k) F) (e : Fin d → Fin r)
    (hr : 0 < r) (hd : r ≤ d) (hW : TransitiveRows W) (hw : W.rank = k)
    (hB : B.det ≠ 0) (hu : LinearIndependent F u) :
    let D := W.submatrix e id
    let M := spectral B u D
    LinearIndependent ℚ M.col ∧ M.rank = D.rank ∧ structuralRank F M = k ∧
      (M.rank = structuralRank F M ↔ LinearIndependent F D.col) := by
  obtain ⟨p,g,hg,hlin⟩ := transversal hW B hB e hr hd
  let A : Matrix (Fin d) (Fin r) F := Matrix.of fun i a => g a (B i (p a))
  let D := W.submatrix e id
  have hA : LinearIndependent F A.col := hlin
  have fw : (A * W).rank = k := (rank_after_injection A W hA).trans hw
  have hm : Admissible (spectral B u D) (A * W) := by
    intro C hc
    rw [pairing_spectral] at hc
    have hv := Fintype.linearIndependent_iff.mp hu _ hc
    rw [pairing_product]
    apply Finset.sum_eq_zero
    intro i _
    rw [← hg i]
    change atom C (g i ∘ fun j => B j (p i)) (g i ∘ D (p i)) = 0
    rw [atom_conjugate, hv, map_zero]
  have hs := structuralRank_of_full hm fw
  have ho := spectral_rank D hB hu
  refine ⟨rational_columns hm fw, ho, hs, ?_⟩
  change (spectral B u D).rank = structuralRank F (spectral B u D) ↔ LinearIndependent F D.col
  rw [ho, hs, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank, rank_eq_finrank_span_cols, eq_comm]

/-- Evaluation of rational polynomials of degree less than r. -/
def evalTable (z : Fin r → F) (A : Matrix (Fin r) (Fin k) ℚ) :=
  vandermonde z * A.map (algebraMap ℚ F)

theorem evalTable_rank (z : Fin r → F) (A : Matrix (Fin r) (Fin k) ℚ)
    (hz : Function.Injective z) : (evalTable z A).rank = A.rank := by
  rw [evalTable, rank_mul_eq_right_of_det_ne_zero _ _ (det_vandermonde_ne_zero_iff.mpr hz),
    rank_base_change]

variable [Normal ℚ F]

theorem evalTable_transitive (z : Fin r → F) (A : Matrix (Fin r) (Fin k) ℚ)
    (hz : Function.Injective z)
    (full : ∀ i x, IsConjRoot ℚ x (z i) ↔ ∃ j, z j = x) :
    TransitiveRows (evalTable z A) := by
  apply transitive_of_roots z hz
  · intro g i
    let ga : F ≃ₐ[ℚ] F := { g with commutes' := by intro a; simp }
    obtain ⟨j,hj⟩ := (full i (g (z i))).mp (isConjRoot_of_algEquiv' (z i) ga)
    exact ⟨j,hj.symm⟩
  · intro i j
    obtain ⟨g,hg⟩ := ((full i (z j)).mpr ⟨j,rfl⟩).exists_algEquiv
    exact ⟨g.toRingEquiv,hg⟩
  · intro g i j hg
    funext a
    simp only [Function.comp_apply, evalTable, Matrix.mul_apply, vandermonde_apply,
      Matrix.map_apply, map_sum, map_mul, map_pow, hg]
    simp

/-- Criterion for polynomial images. The columns of A are the coefficients
of residues on the power basis, and z lists all roots without repetition. -/
theorem polynomial_images {B : Matrix (Fin d) (Fin d) F} {u : Fin d → K}
    (z : Fin r → F) (A : Matrix (Fin r) (Fin k) ℚ) (e : Fin d → Fin r)
    (hr : 0 < r) (hd : r ≤ d) (hz : Function.Injective z)
    (full : ∀ i x, IsConjRoot ℚ x (z i) ↔ ∃ j, z j = x)
    (hA : A.rank = k) (hB : B.det ≠ 0) (hu : LinearIndependent F u) :
    let D := (evalTable z A).submatrix e id
    let M := spectral B u D
    LinearIndependent ℚ M.col ∧ M.rank = D.rank ∧ structuralRank F M = k ∧
      (M.rank = structuralRank F M ↔ LinearIndependent F D.col) ∧
      IsGreatest (Set.range fun f : K →ₗ[F] K => (M.map f).rank) D.rank := by
  have t := spectral_theorem (evalTable z A) e hr hd
    (evalTable_transitive z A hz full) ((evalTable_rank z A hz).trans hA) hB hu
  exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, algebraic_maximum _ hB hu⟩

end OrbitRanks
end
