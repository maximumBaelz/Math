import Mathlib

/-!
# Polarized quaternionic multiplicity spaces

The determinant calculation of the paragraph "When the determinant is
automatic", in split coordinates. The arithmetic inputs are made explicit:
a real splitting with Rosati positivity, the splitting of the Tate module
into 2-by-2 multiplicity blocks, and the adjoint and similitude identities
for its polarization. No involution classification or Galois determinant
formula is assumed.

Here r(D) spans a product of real matrix algebras. The t-indexed split
realizations ρ_t(D) span M₂(F), with pairwise distinct central embeddings.
Both spanning hypotheses are the coordinate versions of scalar extension.
The matrix of the polarization and its identities are given on the full
space, before isolating either factor. The specialization det_eq_cyclotomic
uses a genuine GL₂-valued representation of the absolute Galois group.
-/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Classical

namespace NumberFieldES.Rosati

abbrev Two (F : Type) := Matrix (Fin 2) (Fin 2) F
abbrev Blocks (I : Type) := I → Two ℝ

section RealSplit

variable {D I : Type} [Ring D] [Fintype I] {J : D → D}

/-- In split real coordinates r is the image of the original algebra.
Spanning is scalar extension to the reals. Positivity is that of the
reduced trace of x x†, summed over the real places. -/
structure RealSplit (D I : Type) [Ring D] [Fintype I] (J : D → D) where
  r : D →+* Blocks I
  faithful : Function.Injective r
  span : Submodule.span ℝ (Set.range r) = ⊤
  adj : Blocks I →ₗ[ℝ] Blocks I
  compat : ∀ d, r (J d) = adj (r d)
  anti : ∀ a b, adj (a * b) = adj b * adj a
  invol : ∀ a, adj (adj a) = a
  positive : ∀ a, a ≠ 0 → 0 < ∑ i, (a i * adj a i).trace

variable (P : RealSplit D I J)

/-- A direct consequence of positive definiteness. -/
theorem RealSplit.anisotropic (x : Blocks I) (h : x * P.adj x = 0) : x = 0 := by
  by_contra hn
  have ht := P.positive x hn
  change 0 < ∑ i, ((x * P.adj x) i).trace at ht
  rw [h] at ht
  simp at ht

/-- An idempotent commuting with its adjoint is self-adjoint. The element
p - p p† has zero Rosati norm, so p equals the self-adjoint product p p†. -/
theorem RealSplit.fixed_idempotent (p : Blocks I) (hp : p * p = p)
    (hc : p * P.adj p = P.adj p * p) : P.adj p = p := by
  have hj : P.adj (p - p * P.adj p) = P.adj p - p * P.adj p := by
    rw [map_sub, P.anti, P.invol]
  have h₀ : p * (P.adj p - p * P.adj p) = 0 := by
    rw [mul_sub, ← mul_assoc, hp, sub_self]
  have hx : p - p * P.adj p = 0 := by
    apply P.anisotropic
    rw [hj, sub_mul, h₀]
    have hp' : (p * P.adj p) * (P.adj p - p * P.adj p) = 0 := by
      exact (congrArg (· * (P.adj p - p * P.adj p)) hc).trans
        (by rw [mul_assoc, h₀, mul_zero])
    rw [hp', sub_zero]
  have he := (congrArg P.adj hx)
  rw [hj, map_zero] at he
  exact (sub_eq_zero.mp he).trans (sub_eq_zero.mp hx).symm

/-- Individual central projections in the real product. -/
def projection (i : I) : Blocks I := fun j => if i = j then 1 else 0

theorem RealSplit.fixed_projection (i : I) : P.adj (projection i) = projection i := by
  apply P.fixed_idempotent
  · funext j
    by_cases h : i = j <;> simp [projection, h]
  · funext j
    by_cases h : i = j <;> simp [projection, h]

/-- Hence every tuple of scalar matrices is fixed individually. -/
theorem RealSplit.fixed_scalars (t : I → ℝ) :
    P.adj (fun i => t i • (1 : Two ℝ)) = (fun i => t i • (1 : Two ℝ)) := by
  have he : (fun i => t i • (1 : Two ℝ)) = ∑ i, t i • projection i := by
    funext j
    simp [Finset.sum_apply, projection]
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, P.fixed_projection]

/-- The centre of D is fixed pointwise. -/
theorem RealSplit.fixed_center {E : Type} [Field E] [Algebra E D] (σ : I → E →+* ℝ)
    (hσ : ∀ e i, P.r (algebraMap E D e) i = σ i e • (1 : Two ℝ)) (e : E) :
    J (algebraMap E D e) = algebraMap E D e := by
  apply P.faithful
  rw [P.compat, funext (hσ e)]
  exact P.fixed_scalars (fun i => σ i e)

/-- If every d + Jd is central, that identity extends to the real product
by linearity in both variables. -/
theorem RealSplit.extend_center (h : ∀ d e, Commute (d + J d) e)
    (x y : Blocks I) : Commute (x + P.adj x) y := by
  have hm : ∀ z : Blocks I, z ∈ Submodule.span ℝ (Set.range P.r) := by
    intro z
    rw [P.span]
    exact Submodule.mem_top
  have hd (d : D) : Commute (P.r d + P.adj (P.r d)) y := by
    induction hm y using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨e, rfl⟩ := he
      rw [← P.compat, ← map_add]
      exact (h d e).map P.r
    | zero => exact Commute.zero_right _
    | add _ _ _ _ hx hy => exact hx.add_right hy
    | smul a _ _ hx => exact hx.smul_right a
  induction hm x using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨d, rfl⟩ := he
    exact hd d
  | zero => rw [map_zero, add_zero]; exact Commute.zero_left _
  | add x z _ _ hx hz =>
    rw [map_add, add_add_add_comm]
    exact hx.add_left hz
  | smul a _ _ hx =>
    rw [map_smul, ← smul_add]
    exact hx.smul_left a

/-- The nilpotent test at one real matrix block. If Z²=0 and E₁₂+Z
commutes with E₁₁, its lower left entry vanishes, then so does its
lower right entry. Hence E₁₂ Z=0. -/
theorem nilpotent_test (Z : Two ℝ) (hz : Z * Z = 0)
    (hc : Commute (!![0, 1; 0, 0] + Z) !![1, 0; 0, 0]) :
    !![0, 1; 0, 0] * Z = 0 := by
  have hl := congrArg (fun M : Two ℝ => M 1 0) hc.eq
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hl
  have hr := congrArg (fun M : Two ℝ => M 1 1) hz
  simp [Matrix.mul_apply, Fin.sum_univ_two, hl] at hr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hl, hr]

include P in
/-- Rosati positivity excludes symplectic type, in a form that transfers
from the real splitting back to the original algebra D. -/
theorem RealSplit.noncentral [Nonempty I] : ¬ ∀ d e, Commute (d + J d) e := by
  intro h
  let x : Blocks I := fun _ => !![0, 1; 0, 0]
  let y : Blocks I := fun _ => !![1, 0; 0, 0]
  have hh := P.extend_center h x y
  have hx : x * x = 0 := by
    funext i
    ext j k
    fin_cases j <;> fin_cases k <;> simp [x, Matrix.mul_apply, Fin.sum_univ_two]
  have ha : P.adj x * P.adj x = 0 := by rw [← P.anti, hx, map_zero]
  have he : x * P.adj x = 0 := by
    funext i
    exact nilpotent_test (P.adj x i) (congrFun ha i) (congrFun hh.eq i)
  obtain ⟨i⟩ := ‹Nonempty I›
  have hz := congrArg (fun t : Blocks I => t i 0 1) (P.anisotropic x he)
  simp [x] at hz

end RealSplit

section Multiplicity

variable {F D : Type} [Field F] [CharZero F] [Ring D] {J : D → D}

/-- Standard nondegenerate alternating form on the multiplicity space. -/
def area (F : Type) [Field F] : Two F := !![0, 1; -1, 0]

omit [CharZero F] in
theorem area_det : (area F).det = 1 := by
  simp [area, Matrix.det_fin_two]

omit [CharZero F] in
theorem area_form :
    (area F).toBilin'.IsAlt ∧ (area F).toBilin'.Nondegenerate := by
  refine ⟨?_, (Matrix.nondegenerate_of_det_ne_zero (by rw [area_det]; exact one_ne_zero)).toBilin'⟩
  intro x
  simp [Matrix.toBilin'_apply, area, Fin.sum_univ_two]
  ring

theorem skew_matrix (A : Two F) (h : A = -Aᵀ) :
    A = A 0 1 • area F := by
  have hd (i : Fin 2) : A i i = 0 := by
    have hi : A i i = -A i i := congrArg (fun M : Two F => M i i) h
    have h0 : (2:F) * A i i = 0 := by
      rw [two_mul]
      exact (congrArg (· + A i i) hi).trans (neg_add_cancel _)
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hl : A 1 0 = -A 0 1 := congrArg (fun M : Two F => M 1 0) h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [area, hd, hl]

omit [CharZero F] in
theorem area_adjoint (X : Two F) :
    Xᵀ * area F = area F * (X.trace • (1 : Two F) - X) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, area, Matrix.trace, Fin.sum_univ_two, Matrix.one_apply]

/-- A nonzero alternating adjoint form on U would force the involution
to be X ↦ tr(X) I − X. -/
theorem symplectic_trace {A X Y : Two F} (h : A = -Aᵀ) (ha : A ≠ 0)
    (he : Xᵀ * A = A * Y) : X + Y = X.trace • (1 : Two F) := by
  have hu : A 0 1 ≠ 0 := by
    intro hz
    exact ha ((skew_matrix A h).trans (by rw [hz, zero_smul]))
  rw [skew_matrix A h, Matrix.mul_smul, Matrix.smul_mul] at he
  have ht := smul_right_injective (Two F) hu he
  rw [area_adjoint] at ht
  have hc := congrArg (fun Z : Two F => (area F)⁻¹ * Z) ht
  have hd : IsUnit (area F).det := by rw [area_det]; exact isUnit_one
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul] at hc
  rw [← hc]
  abel

/-- Faithful realization in a single split factor rules out any nonzero
compatible alternating form on U. -/
theorem no_skew {I : Type} [Fintype I] [Nonempty I] (P : RealSplit D I J)
    (ρ : D →+* Two F) (hρ : Function.Injective ρ) {A : Two F}
    (h : A = -Aᵀ) (he : ∀ d, (ρ d)ᵀ * A = A * ρ (J d)) : A = 0 := by
  by_contra hn
  apply P.noncentral
  intro d e
  change (d + J d) * e = e * (d + J d)
  apply hρ
  rw [map_mul, map_mul, map_add, symplectic_trace h hn (he d),
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Multiplicity

section Polarization

variable {D I F E T : Type} [Ring D] [Fintype I] [Nonempty I]
  [Field F] [CharZero F] [Field E] [Algebra E D] [Fintype T] {J : D → D}

/-- In a basis of each U and W, the polarization has blocks B t u r s
pairing U_t ⊗ e_r with U_u ⊗ e_s. The kernel condition is nondegeneracy
on the entire Tate space, with no orthogonality or factorization imposed. -/
structure Polarization (D I F E T : Type) [Ring D] [Fintype I] [Field F]
    [Field E] [Algebra E D] [Fintype T] (J : D → D) where
  realSplit : RealSplit D I J
  realEmb : I → E →+* ℝ
  realCenter : ∀ e i, realSplit.r (algebraMap E D e) i = realEmb i e • (1 : Two ℝ)
  emb : T → E →+* F
  distinct : Function.Injective emb
  ρ : T → D →+* Two F
  faithful : ∀ t, Function.Injective (ρ t)
  span : ∀ t, Submodule.span F (Set.range (ρ t)) = ⊤
  center : ∀ t e, ρ t (algebraMap E D e) = emb t e • (1 : Two F)
  B : T → T → Fin 2 → Fin 2 → Two F
  skew : ∀ t u r s, B t u r s = -(B u t s r)ᵀ
  pairing : ∀ t u r s d, (ρ t d)ᵀ * B t u r s = B t u r s * ρ u (J d)
  nondeg : ∀ x : T → Fin 2 → Fin 2 → F,
    (∀ t r, ∑ u, ∑ s, B t u r s *ᵥ x u s = 0) → x = 0

namespace Polarization

variable (P : Polarization D I F E T J)

omit [Nonempty I] [CharZero F] in
/-- The fixed centre forces different embedding summands to be orthogonal. -/
theorem orthogonal {t u : T} (htu : t ≠ u) (r s : Fin 2) : P.B t u r s = 0 := by
  by_contra hn
  apply htu
  apply P.distinct
  apply RingHom.ext
  intro e
  have he := P.pairing t u r s (algebraMap E D e)
  rw [P.realSplit.fixed_center P.realEmb P.realCenter, P.center, P.center,
       Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
       Matrix.one_mul, Matrix.mul_one] at he
  exact smul_left_injective F hn he

/-- The diagonal W entries of B are skew forms on U, and therefore vanish. -/
theorem diagonal_zero (t : T) (r : Fin 2) : P.B t t r r = 0 :=
  no_skew P.realSplit (P.ρ t) (P.faithful t) (P.skew t t r r) (P.pairing t t r r)

/-- The symmetric part in the W indices likewise gives a skew form on U. -/
theorem swap (t : T) (r s : Fin 2) : P.B t t r s = -P.B t t s r := by
  apply eq_neg_of_add_eq_zero_left
  apply no_skew P.realSplit (P.ρ t) (P.faithful t)
  · rw [Matrix.transpose_add, neg_add, ← P.skew t t s r, ← P.skew t t r s, add_comm]
  · intro d
    rw [mul_add, add_mul, P.pairing, P.pairing]

/-- Gram matrix of the symmetric form on U. -/
def gram (t : T) : Two F := P.B t t 0 1

theorem symmetric (t : T) : (P.gram t).IsSymm := by
  have hs := P.skew t t 1 0
  rw [P.swap t 1 0] at hs
  exact (neg_inj.mp hs).symm

/-- The original form factors as S ⊗ J in the two chosen bases. -/
theorem tensor (t : T) (r s : Fin 2) : P.B t t r s = area F r s • P.gram t := by
  fin_cases r <;> fin_cases s <;>
    simp [gram, area, P.diagonal_zero, P.swap t 1 0]

/-- Nondegeneracy of the full Tate pairing descends to the symmetric
factor. A vector in its kernel, inserted at e₁ in a single summand, would
otherwise give a vector in the kernel of the polarization. -/
theorem det_ne_zero (t : T) : (P.gram t).det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let x : T → Fin 2 → Fin 2 → F := fun u s => if u = t ∧ s = 0 then v else 0
  have hx : x = 0 := by
    apply P.nondeg
    intro u r
    apply Finset.sum_eq_zero
    intro w _
    apply Finset.sum_eq_zero
    intro s _
    by_cases h : w = t ∧ s = 0
    · obtain ⟨hw, hs⟩ := h
      subst w s
      by_cases hu : u = t
      · subst u
        rw [P.tensor, Matrix.smul_mulVec]
        simp [x,hz]
      · rw [P.orthogonal hu, Matrix.zero_mulVec]
    · simp [x,h]
  apply hv
  simpa [x] using congrFun (congrFun hx t) 0

theorem factors (t : T) :
    (P.gram t).toBilin'.IsSymm ∧ (P.gram t).toBilin'.Nondegenerate ∧
    (area F).toBilin'.IsAlt ∧ (area F).toBilin'.Nondegenerate ∧
    ∀ r s, P.B t t r s = area F r s • P.gram t :=
  ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr (P.symmetric t),
    (Matrix.nondegenerate_of_det_ne_zero (P.det_ne_zero t)).toBilin',
    area_form.1, area_form.2, P.tensor t⟩

/-- The adjoint identity determines the form on U up to scalar. Multiplying
another solution B by S⁻¹ on the left gives an element commuting with the
full split algebra, so it is scalar. -/
theorem unique_up_to_scalar (t : T) (B : Two F)
    (hb : ∀ d, (P.ρ t d)ᵀ * B = B * P.ρ t (J d)) :
    ∃ c : F, B = c • P.gram t := by
  let Z : Two F := (P.gram t)⁻¹ * B
  have hdet : IsUnit (P.gram t).det := isUnit_iff_ne_zero.mpr (P.det_ne_zero t)
  have hz : P.gram t * Z = B := by
    dsimp [Z]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hj (d : D) : J (J d) = d := by
    apply P.realSplit.faithful
    rw [P.realSplit.compat, P.realSplit.compat, P.realSplit.invol]
  have hc (d : D) : Commute (P.ρ t d) Z := by
    have he : (P.ρ t (J d))ᵀ * P.gram t = P.gram t * P.ρ t d := by
      have hd := P.pairing t t 0 1 (J d)
      rw [hj] at hd
      exact hd
    have he' : P.gram t * (P.ρ t d * Z) = P.gram t * (Z * P.ρ t d) := by
      rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, hz, hb, hj,
        ← Matrix.mul_assoc (P.gram t) Z, hz]
    have hu := congrArg (fun M : Two F => (P.gram t)⁻¹ * M) he'
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at hu
    exact hu
  have hall (X : Two F) : Commute X Z := by
    have hm : X ∈ Submodule.span F (Set.range (P.ρ t)) := by
      rw [P.span]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem _ he =>
      obtain ⟨d, rfl⟩ := he
      exact hc d
    | zero => exact Commute.zero_left _
    | add _ _ _ _ hx hy => exact hx.add_left hy
    | smul c _ _ hx => exact hx.smul_left c
  obtain ⟨c, hc'⟩ := Matrix.mem_range_scalar_of_commute_single
    (M := Z) (fun i j _ => hall _)
  have hsc : Matrix.scalar (Fin 2) c = c • (1 : Two F) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  refine ⟨c, ?_⟩
  rw [← hz, ← hc', hsc, Matrix.mul_smul, Matrix.mul_one]


/-- The multiplier identity in W indices. It describes the induced
action of 1 ⊗ M on the polarization. -/
def Similitude (t : T) (M : Two F) (c : F) : Prop :=
  ∀ i j, (∑ r, ∑ s, (M r i * M s j) • P.B t t r s) = c • P.B t t i j

/-- Alternation and nondegeneracy force det(M) to be the multiplier. -/
theorem det_eq_multiplier (t : T) {M : Two F} {c : F}
    (h : P.Similitude t M c) : M.det = c := by
  have hz : P.gram t ≠ 0 := by
    intro hn
    have ht := P.det_ne_zero t
    rw [hn, Matrix.det_zero] at ht
    exact ht rfl
  have he := h 0 1
  simp only [Fin.sum_univ_two, P.diagonal_zero, P.swap t 1 0, smul_zero, zero_add, add_zero,
    smul_neg, ← sub_eq_add_neg, ← sub_smul] at he
  apply smul_left_injective F hz
  rw [Matrix.det_fin_two, mul_comm (M 0 1)]
  exact he


/-- Evaluating on decomposable tensors gives precisely the product of the
two bilinear forms, with no change of scale. -/
theorem tensor_eval (t : T) (u v x y : Fin 2 → F) :
    ∑ r, ∑ s, (x r * y s) * ((P.B t t r s).toBilin' u v) =
      (P.gram t).toBilin' u v * ((area F).toBilin' x y) := by
  simp [Fin.sum_univ_two, P.diagonal_zero, P.swap t 1 0, gram,
    Matrix.toBilin'_apply, area]
  ring

/-- The multiplier on the second factor is the original one. -/
theorem multiplicity_multiplier (t : T) {M : Two F} {c : F}
    (h : P.Similitude t M c) (x y : Fin 2 → F) :
    (area F).toBilin' (M *ᵥ x) (M *ᵥ y) = c * ((area F).toBilin' x y) := by
  rw [← P.det_eq_multiplier t h]
  simp [Matrix.toBilin'_apply, Fin.sum_univ_two, area, Matrix.det_fin_two]
  ring

/-- The determinant formula for a Galois action in the split Tate
coordinates. The hypothesis is the Weil-pairing identity on the original
polarization. The character on the right is Mathlib's cyclotomic character,
with its values included in the coefficient field. -/
theorem det_eq_cyclotomic {K : Type} [Field K] [CharZero K] (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℤ_[ℓ] F]
    (M : T → (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →*
      Matrix.GeneralLinearGroup (Fin 2) F)
    (weil : ∀ t g, P.Similitude t (M t g).val
      (algebraMap ℤ_[ℓ] F (cyclotomicCharacter (AlgebraicClosure K) ℓ g.toRingEquiv).val)) :
    ∀ t g, (M t g).val.det =
      algebraMap ℤ_[ℓ] F (cyclotomicCharacter (AlgebraicClosure K) ℓ g.toRingEquiv).val :=
  fun t g => P.det_eq_multiplier t (weil t g)

end Polarization
end Polarization

end NumberFieldES.Rosati

#print axioms NumberFieldES.Rosati.RealSplit.fixed_center
#print axioms NumberFieldES.Rosati.RealSplit.noncentral
#print axioms NumberFieldES.Rosati.Polarization.orthogonal
#print axioms NumberFieldES.Rosati.Polarization.factors
#print axioms NumberFieldES.Rosati.Polarization.unique_up_to_scalar
#print axioms NumberFieldES.Rosati.Polarization.tensor_eval
#print axioms NumberFieldES.Rosati.Polarization.multiplicity_multiplier
#print axioms NumberFieldES.Rosati.Polarization.det_eq_cyclotomic

