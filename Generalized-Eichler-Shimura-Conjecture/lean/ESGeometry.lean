import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Basis.MulOpposite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A matrix centralizer bound under Brauer equivalence

The key statement is `ESGeometry.brauerBound`. Let H be a finite-dimensional central
division algebra over ℚ. Let C and R be central simple algebras of equal dimension
over E and of equal Brauer class, with a rational algebra map from H to R. If C and
a rational division algebra D act on H^k by commuting matrices, then dimℚ D ≤ k.

The proof works with the matrix equivalence in Mathlib's definition of the Brauer
group. After amplification it uses the density theorem on the column bimodule and
matrix units to prove a dimension inequality. It does not require a group law on
the Brauer quotient, nor any assumption that a given centralizer is maximal.

For k = 2[E:ℚ], this excludes an E-division algebra D of dimension four over E.
The identification of the geometric endomorphism algebra and the local invariant
comparison giving the Brauer equality are separate inputs.
-/

noncomputable section

open Module Matrix MulOpposite TensorProduct

namespace ESGeometry

variable {H : Type} [Ring H] [Algebra ℚ H] {I : Type} [Fintype I] [DecidableEq I]

/-- Left matrix multiplication on H-valued columns. -/
def left : Matrix I I H →ₐ[ℚ] Module.End ℚ (I → H) where
  toFun M := {
    toFun := M.mulVec
    map_add' := Matrix.mulVec_add M
    map_smul' := fun r v => Matrix.mulVec_smul M r v }
  map_add' A B := LinearMap.ext (Matrix.add_mulVec A B)
  map_zero' := LinearMap.ext (fun v => Matrix.zero_mulVec v)
  map_one' := LinearMap.ext (fun v => Matrix.one_mulVec v)
  map_mul' A B := LinearMap.ext (fun v => (Matrix.mulVec_mulVec v A B).symm)
  commutes' r := by
    apply LinearMap.ext
    intro x
    change (algebraMap ℚ (Matrix I I H) r) *ᵥ x = r • x
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Right multiplication acts through the opposite algebra. -/
def right : Hᵐᵒᵖ →ₐ[ℚ] Module.End ℚ (I → H) where
  toFun a := {
    toFun := fun v i => v i * a.unop
    map_add' := fun x y => funext (fun i => add_mul (x i) (y i) _)
    map_smul' := fun r v => funext (fun i => smul_mul_assoc r (v i) a.unop) }
  map_add' a b := LinearMap.ext (fun v => funext fun i => mul_add (v i) a.unop b.unop)
  map_zero' := LinearMap.ext (fun v => funext fun i => mul_zero (v i))
  map_one' := LinearMap.ext (fun v => funext fun i => mul_one (v i))
  map_mul' a b := LinearMap.ext (fun v => funext fun i => (mul_assoc (v i) b.unop a.unop).symm)
  commutes' r := by
    apply LinearMap.ext
    intro v
    funext i
    change v i * algebraMap ℚ H r = r • v i
    rw [← Algebra.commutes, Algebra.smul_def]

lemma lrComm (M : Matrix I I H) (h : Hᵐᵒᵖ) :
    Commute (left M) (right h) := by
  apply LinearMap.ext
  intro v
  funext i
  change (∑ j, M i j * (v j * h.unop)) = (∑ j, M i j * v j) * h.unop
  simp only [Finset.sum_mul, mul_assoc]

abbrev Bi (I H : Type) [Ring H] [Algebra ℚ H] := Matrix I I H ⊗[ℚ] Hᵐᵒᵖ

/-- The natural action of the enveloping tensor product. -/
def standard : Bi I H →ₐ[ℚ] Module.End ℚ (I → H) :=
  Algebra.TensorProduct.lift left right lrComm

lemma std_apply (M : Matrix I I H) (h : Hᵐᵒᵖ) (v : I → H) :
    standard (M ⊗ₜ[ℚ] h) v = M *ᵥ (fun i => v i * h.unop) := by
  rw [standard, Algebra.TensorProduct.lift_tmul]
  rfl

def colM (i : I) (v : I → H) : Matrix I I H :=
  Matrix.of fun j k => if k = i then v j else 0

omit [Algebra ℚ H] in
lemma colM_apply (i : I) (v x : I → H) (j : I) :
    (colM i v *ᵥ x) j = v j * x i := by
  simp [Matrix.mulVec, dotProduct, colM, ite_mul]

/-- Jacobson density applied to the natural bimodule of column vectors over H. -/
theorem biDensity [Algebra.IsCentral ℚ H] [Nontrivial H] [Nonempty I] [FiniteDimensional ℚ H]
    (divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1) :
    Function.Surjective (standard (I := I) (H := H)) := by
  classical
  let : Module (Bi I H) (I → H) := Module.compHom _ standard.toRingHom
  have acts (M : Matrix I I H) (v : I → H) :
      (M ⊗ₜ[ℚ] (1 : Hᵐᵒᵖ)) • v = M *ᵥ v := by
    change standard _ v = _
    simp only [std_apply, unop_one, mul_one]
  have actr (h : H) (v : I → H) :
      ((1 : Matrix I I H) ⊗ₜ[ℚ] op h) • v = fun i => v i * h := by
    change standard _ v = _
    simp only [std_apply, unop_op, Matrix.one_mulVec]
  let : IsSimpleModule (Bi I H) (I → H) := by
    refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
    intro x hx y
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨u, hu⟩ := divH (x i) hi
    refine ⟨(colM i (fun j => y j * u)) ⊗ₜ[ℚ] 1, ?_⟩
    change (colM i (fun j => y j * u) ⊗ₜ[ℚ] (1 : Hᵐᵒᵖ)) • x = y
    rw [acts]
    funext j
    rw [colM_apply, mul_assoc, hu, mul_one]
  -- A bimodule endomorphism is determined by one column and is central.
  have schur (f : Module.End (Bi I H) (I → H)) : ∃ a : ℚ, ∀ v : I → H, f v = a • v := by
    let i : I := Classical.arbitrary I
    let e : I → H := Pi.single i 1
    let c := f e i
    have fmul (v : I → H) (j : I) : f v j = v j * c := by
      have h := f.map_smul (colM i v ⊗ₜ[ℚ] (1 : Hᵐᵒᵖ)) e
      rw [acts, acts] at h
      have hv : colM i v *ᵥ e = v := by
        funext k
        simp [colM_apply, e]
      rw [hv] at h
      exact (congrFun h j).trans (colM_apply i v (f e) j)
    have hc : c ∈ Subalgebra.center ℚ H := by
      apply Subalgebra.mem_center_iff.mpr
      intro h
      have hm := f.map_smul ((1 : Matrix I I H) ⊗ₜ[ℚ] op h) e
      rw [actr, actr] at hm
      have hmi := congrFun hm i
      rw [fmul] at hmi
      change (e i * h) * c = c * h at hmi
      simpa [e] using hmi
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hc)
    refine ⟨a, fun v => ?_⟩
    funext k
    rw [fmul, ← ha, ← Algebra.commutes]
    exact (Algebra.smul_def a (v k)).symm
  intro f
  let F : Module.End (Module.End (Bi I H) (I → H)) (I → H) :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro g v
        change f (g v) = g (f v)
        obtain ⟨a, ha⟩ := schur g
        rw [ha, ha, map_smul] }
  let b := Module.finBasis ℚ (I → H)
  obtain ⟨r, hr⟩ := jacobson_density F (Finset.univ.image b)
  refine ⟨r, b.ext (fun i => ?_)⟩
  exact (hr (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))).symm

/-- Density and dimension give a split matrix algebra. -/
theorem biBijective [Algebra.IsCentral ℚ H] [Nontrivial H] [Nonempty I] [FiniteDimensional ℚ H]
    (divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1) :
    Function.Bijective (standard (I := I) (H := H)) := by
  have hsurj := biDensity (I := I) divH
  refine ⟨?_, hsurj⟩
  change Function.Injective (standard (I := I) (H := H)).toLinearMap
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr
  · exact hsurj
  · unfold Bi Module.End
    rw [finrank_tensorProduct, finrank_matrix, finrank_linearMap,
        ← (MulOpposite.opLinearEquiv ℚ (M := H)).finrank_eq, finrank_pi_fintype]
    simp
    ring

section
variable {D V : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]

/-- Matrix units isolate one coefficient at a time in the sum of D-orbits. -/
theorem commutingBound
    (A : D →ₐ[ℚ] Module.End ℚ V)
    (B : Matrix I I ℚ →ₐ[ℚ] Module.End ℚ V)
    (hab : ∀ d M, Commute (A d) (B M))
    (divD : ∀ x : D, x ≠ 0 → ∃ y, y * x = 1) :
    Fintype.card I * finrank ℚ D ≤ finrank ℚ V := by
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨j, hj⟩ : ∃ j : I, B (Matrix.single j j 1) w ≠ 0 := by
    by_contra! h
    have hz : (∑ i : I, B (Matrix.single i i 1)) w = 0 := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero (fun i _ => h i)
    rw [← map_sum, Matrix.sum_single_one, map_one] at hz
    exact hw hz
  let G : (I → D) →ₗ[ℚ] V := {
    toFun := fun x => ∑ i : I, A (x i) (B (Matrix.single i j 1) w)
    map_add' := by
      intro x y
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
        RingHom.id_apply] }
  have hG : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro x hx
    funext i
    by_contra h
    obtain ⟨u, hu⟩ := divD (x i) h
    have target : A (x i) (B (Matrix.single j j 1) w) = 0 := by
      have heq := congrArg (B (Matrix.single j i 1)) hx
      change B _ (∑ k : I, A (x k) (B (Matrix.single k j 1) w)) = B _ 0 at heq
      rw [map_zero, map_sum, Finset.sum_eq_single i] at heq
      · rw [← Module.End.mul_apply, ← (hab _ _).eq, Module.End.mul_apply,
          ← Module.End.mul_apply (B _) (B _), ← map_mul, Matrix.single_mul_single_same, one_mul] at heq
        exact heq
      · intro k _ hki
        rw [← Module.End.mul_apply, ← (hab _ _).eq, Module.End.mul_apply,
          ← Module.End.mul_apply (B _) (B _), ← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ hki.symm,
          map_zero, LinearMap.zero_apply, map_zero]
      · simp
    have hh := congrArg (A u) target
    rw [← Module.End.mul_apply, ← map_mul, hu, map_one, Module.End.one_apply, map_zero] at hh
    exact hj hh
  have h := LinearMap.finrank_le_finrank_of_injective hG
  simpa [finrank_pi_fintype] using h

end

variable {J : Type} [Fintype J] [DecidableEq J]
    [Algebra.IsCentral ℚ H] [Nontrivial H] [FiniteDimensional ℚ H]
    {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]

/-- Cancel the right H-action via the identified split endomorphism algebra. -/
theorem matrixBound [Nonempty I] [Nonempty J]
    (A : D →ₐ[ℚ] Matrix J J H)
    (B : Matrix I I H →ₐ[ℚ] Matrix J J H)
    (hab : ∀ d M, Commute (A d) (B M))
    (divD : ∀ x : D, x ≠ 0 → ∃ y, y * x = 1)
    (divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1) :
    Fintype.card I * finrank ℚ D ≤ Fintype.card J := by
  let a := left.comp A
  let b : Bi I H →ₐ[ℚ] Module.End ℚ (J → H) :=
    Algebra.TensorProduct.lift (left.comp B) right (fun M h => lrComm (B M) h)
  have hb (d : D) (x : Bi I H) : Commute (a d) (b x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | tmul M h =>
      change Commute (left (A d)) (left (B M) * right h)
      exact ((hab d M).map left).mul_right (lrComm (A d) h)
  let e := AlgEquiv.ofBijective _ (biBijective (I := I) divH)
  let f := LinearMap.toMatrixAlgEquiv (Module.finBasis ℚ (I → H))
  let b' := b.comp (e.symm.toAlgHom.comp f.symm.toAlgHom)
  have h := commutingBound a b' (fun d M => hb d _) divD
  rw [Fintype.card_fin, finrank_pi_fintype, finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [mul_right_comm] at h
  exact Nat.le_of_mul_le_mul_right h (Module.finrank_pos (R := ℚ) (M := H))

variable {E : Type} [Field E] [Algebra ℚ E] {C R : CSA.{0,0} E}
    [Algebra ℚ C] [Algebra ℚ R]

/-- Equal dimensions force equal matrix sizes in the witness of Brauer equivalence. -/
theorem stableIso (h : IsBrauerEquivalent C R)
    (hCR : finrank E C = finrank E R) :
    ∃ n : ℕ, n ≠ 0 ∧ Nonempty (Matrix (Fin n) (Fin n) R ≃ₐ[ℚ] Matrix (Fin n) (Fin n) C) := by
  obtain ⟨n, m, hn, _, ⟨iso⟩⟩ := h
  have heq := iso.toLinearEquiv.finrank_eq
  rw [finrank_matrix, finrank_matrix, Fintype.card_fin, Fintype.card_fin, hCR] at heq
  have hsq := Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := E) (M := R)) heq
  have hnm : n = m := by nlinarith
  subst m
  exact ⟨n, hn, ⟨iso.symm.restrictScalars ℚ⟩⟩

/-- A division algebra acting on H^k and commuting with C has rational dimension at most k
provided C is stably isomorphic to an equally large algebra containing H. -/
theorem brauerBound [Nonempty J]
    (a : D →ₐ[ℚ] Matrix J J H)
    (c : C →ₐ[ℚ] Matrix J J H)
    (u : H →ₐ[ℚ] R)
    (hac : ∀ d x, Commute (a d) (c x))
    (h : IsBrauerEquivalent C R)
    (hCR : finrank E C = finrank E R)
    (divD : ∀ x : D, x ≠ 0 → ∃ y, y * x = 1)
    (divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1) :
    finrank ℚ D ≤ Fintype.card J := by
  obtain ⟨n, hn, ⟨iso⟩⟩ := stableIso h hCR
  let : NeZero n := ⟨hn⟩
  let flat := Matrix.compAlgEquiv (Fin n) J H ℚ
  let scalar := Matrix.scalarAlgHom (Fin n) ℚ (α := Matrix J J H)
  let A := flat.toAlgHom.comp (scalar.comp a)
  let B := flat.toAlgHom.comp (c.mapMatrix.comp (iso.toAlgHom.comp (u.mapMatrix (m := Fin n))))
  have hcomm (d : D) (M : Matrix (Fin n) (Fin n) H) : Commute (A d) (B M) := by
    let N := iso (u.mapMatrix M)
    have haux : Commute (scalar (a d)) (c.mapMatrix N) := by
      change scalar (a d) * c.mapMatrix N = c.mapMatrix N * scalar (a d)
      ext i j : 1
      rw [show scalar (a d) = Matrix.diagonal (fun _ => a d) from rfl,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      exact (hac d (N i j)).eq
    exact haux.map flat
  have bound := matrixBound A B hcomm divD divH
  rw [Fintype.card_prod, Fintype.card_fin] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.pos_of_ne_zero hn)

variable [FiniteDimensional ℚ E] [Algebra E D] [IsScalarTower ℚ E D]
    {S : Type} [Ring S] [Algebra ℚ S]

/-- The geometric endomorphism algebra has matrix size 2[E:ℚ]. The D-action would
force its matrix size to be at least 4[E:ℚ], ruling out the division branch. -/
theorem noDivision
    (s : S ≃ₐ[ℚ] Matrix (Fin (2 * finrank ℚ E)) (Fin (2 * finrank ℚ E)) H)
    (d : D →ₐ[ℚ] S)
    (c : C →ₐ[ℚ] S)
    (u : H →ₐ[ℚ] R)
    (hdc : ∀ x y, Commute (d x) (c y))
    (h : IsBrauerEquivalent C R)
    (hCR : finrank E C = finrank E R)
    (hD : finrank E D = 4)
    (divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1) :
    ¬ (∀ x : D, x ≠ 0 → ∃ y, y * x = 1) := by
  intro divD
  have hE := Module.finrank_pos (R := ℚ) (M := E)
  let : NeZero (2 * finrank ℚ E) := ⟨by omega⟩
  have bound := brauerBound (s.toAlgHom.comp d) (s.toAlgHom.comp c) u
    (fun x y => (hdc x y).map s) h hCR divD divH
  rw [Fintype.card_fin, ← Module.finrank_mul_finrank ℚ E D, hD] at bound
  omega

/-- Formulation using equality in Mathlib's Brauer quotient. The scalar extension
identification supplies the map from H by the right tensor factor. -/
theorem noDivisionOfClass
    (s : S ≃ₐ[ℚ] Matrix (Fin (2 * finrank ℚ E)) (Fin (2 * finrank ℚ E)) H)
    (d : D →ₐ[ℚ] S)
    (c : C →ₐ[ℚ] S)
    (r : (E ⊗[ℚ] H) ≃ₐ[ℚ] R)
    (hdc : ∀ x y, Commute (d x) (c y))
    (h : (Quotient.mk (Brauer.CSA_Setoid E) C : BrauerGroup E) =
      Quotient.mk (Brauer.CSA_Setoid E) R)
    (hCR : finrank E C = finrank E R)
    (hD : finrank E D = 4)
    (divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1) :
    ¬ (∀ x : D, x ≠ 0 → ∃ y, y * x = 1) :=
  noDivision s d c (r.toAlgHom.comp Algebra.TensorProduct.includeRight)
    hdc (Quotient.exact h) hCR hD divH

end ESGeometry

