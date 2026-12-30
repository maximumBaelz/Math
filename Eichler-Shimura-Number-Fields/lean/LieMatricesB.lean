import LieEntriesA
import LieMatrixClearA
/-! The endomorphism algebra of a power, including its integral coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie.Power

variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K} {N r : ℕ}
    {D : Type} [DivisionRing D] [Algebra P.E D]
    (U : Power P A r) (M : RationalModel P D)

def coordinates (f : IntegralEnd A) : Matrix (Fin r) (Fin r) D :=
  Matrix.of fun i j => M.emb (U.entry f i j)

theorem coordinates_one (f : IntegralEnd A) (hf : f.val = 𝟙 _) :
    U.coordinates M f = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change M.emb (U.entry f i j) = _
  have he := U.entry_one f hf i j
  by_cases e : i = j
  · simp only [e, ↓reduceIte] at he ⊢
    exact M.one _ he
  · simp only [e, ↓reduceIte] at he ⊢
    exact M.zero _ he

theorem coordinates_mul [IsCommMonObj P.A.X] [IsCommMonObj A.X] (f g h : IntegralEnd A)
    (he : h.val = g.val ≫ f.val) : U.coordinates M h = U.coordinates M f * U.coordinates M g := by
  ext i j
  rw [Matrix.mul_apply]
  change M.emb (U.entry h i j) = _
  let u (k : Fin r) : EndZ P :=
    have : IsMonHom (U.entry g k j).val := (U.entry g k j).property
    have : IsMonHom (U.entry f i k).val := (U.entry f i k).property
    ⟨(U.entry g k j).val ≫ (U.entry f i k).val, inferInstance⟩
  rw [M.on_prod Finset.univ u _ (U.entry_mul f g h he i j)]
  exact Finset.sum_congr rfl (fun k _ => M.mul _ _ _ rfl)

theorem coordinates_den [IsCommMonObj P.A.X] [IsCommMonObj A.X] (h : P.A.EndRank N)
    (x : Matrix (Fin r) (Fin r) D) :
    ∃ (n : ℕ) (f : IntegralEnd A), n ≠ 0 ∧ U.coordinates M f = n • x := by
  obtain ⟨m, u, hm, hu⟩ := M.common h (fun ij : Fin r × Fin r => x ij.1 ij.2)
  let a := fun i j => u (i, j)
  refine ⟨m, U.assemble a, hm, ?_⟩
  ext i j
  change M.emb (U.entry (U.assemble a) i j) = m • x i j
  rw [U.entry_assemble]
  exact hu (i, j)

/-- An actual matrix algebra model of the rational endomorphisms of A.
Matrix entries are obtained by composing each morphism with the sections
and projections of the chosen power. -/
def model (h : P.A.EndRank N) : RationalEnd A (Matrix (Fin r) (Fin r) D) := by
  have : IsCommMonObj P.A.X := commOfRank h
  have : IsCommMonObj A.X := U.comm
  exact {
    emb := U.coordinates M
    inj := fun _ _ e => U.entry_injective (funext fun i => funext fun j =>
      M.inj (congrArg (fun x : Matrix (Fin r) (Fin r) D => x i j) e))
    one := U.coordinates_one M
    add := fun f g u e => Matrix.ext (fun i j => M.add _ _ _ (U.entry_add f g u e i j))
    mul := U.coordinates_mul M
    den := U.coordinates_den M h }

/-- Canonical comparison with any given rational endomorphism algebra.
No division ring structure is imposed on R. -/
theorem comparison [CharZero D] (h : P.A.EndRank N) {R : Type} [Ring R] [Algebra ℚ R]
    (Y : RationalEnd A R) :
    ∃! e : R ≃ₐ[ℚ] Matrix (Fin r) (Fin r) D, ∀ f i j,
      e (Y.emb f) i j = M.emb (U.entry f i j) := by
  have : IsCommMonObj P.A.X := commOfRank h
  have : IsCommMonObj A.X := U.comm
  obtain ⟨e, he, hu⟩ := Y.unique (U.model M h)
  refine ⟨e, fun f i j => ?_, ?_⟩
  · rw [he]
    rfl
  · intro v hv
    exact hu v (fun f => Matrix.ext fun i j => hv f i j)

end NumberFieldES.Lie.Power
#print axioms NumberFieldES.Lie.Power.model
#print axioms NumberFieldES.Lie.Power.comparison