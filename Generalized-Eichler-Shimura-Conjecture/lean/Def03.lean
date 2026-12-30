import ESRosati
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Matrix
open scoped Classical
namespace NumberFieldES.Definite
open NumberFieldES.Rosati

variable {D F : Type} [Ring D] [Field F] [CharZero F] {J : D → D}

/-- The real components of a positive involution at a Hamilton factor. -/
structure RealData (D : Type) [Ring D] (J : D → D) where
  r : D →+* Quaternion ℝ
  faithful : Function.Injective r
  adj : Quaternion ℝ →ₗ[ℝ] Quaternion ℝ
  compat : ∀ d, r (J d) = adj (r d)
  one : adj 1 = 1
  invol : ∀ q, adj (adj q) = q
  positive : ∀ q, q ≠ 0 → 0 < (q * adj q).re

theorem RealData.central (A : RealData D J) (d e : D) : Commute (d + J d) e := by
  let q := A.r d + A.adj (A.r d)
  have hq : A.adj q = q := by simp [q,A.invol,add_comm]
  let y := q - q.re • (1 : Quaternion ℝ)
  have hy : A.adj y = y := by simp [y,A.one,hq]
  have hr : y.re = 0 := by simp [y]
  have he : y = 0 := by
    by_contra ne
    have h := A.positive y ne
    rw [hy, Quaternion.re_mul, hr] at h
    nlinarith [sq_nonneg y.imI, sq_nonneg y.imJ, sq_nonneg y.imK]
  change q - q.re • (1 : Quaternion ℝ) = 0 at he
  apply A.faithful
  rw [map_mul, map_mul, map_add, A.compat]
  change q * A.r e = A.r e * q
  rw [sub_eq_zero.mp he, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem no_unipotent (S M : Two F) (c : F) (hs : Sᵀ = S) (hd : S.det ≠ 0)
    (hc : Mᵀ * S * M = c • S) (hu : (M - 1)^2 = 0) : M = 1 := by
  let N := M - 1
  have hn : N*N = 0 := by rw [← pow_two]; exact hu
  have ht : Nᵀ*Nᵀ = 0 := by rw [← transpose_mul,hn,transpose_zero]
  have hm : M * N = N := by
    calc
      _ = (N+1) * N := by simp [N]
      _ = N := by rw [add_mul,hn,zero_add,one_mul]
  have h1 : Mᵀ * (S*N) = c • (S*N) := by
    rw [← Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, hc, Matrix.smul_mul,hm]
  have h2 : Nᵀ * (S*N) = (c-1) • (S*N) := by
    rw [show Nᵀ = Mᵀ-1 by simp [N], sub_mul,h1,one_mul,sub_smul,one_smul]
  have h3 : (c-1) • (c-1) • (S*N) = 0 := by
    rw [← h2, ← Matrix.mul_smul, ← h2, ← Matrix.mul_assoc, ht, zero_mul]
  have inv : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have zero (z : S*N = 0) : M = 1 := by
    have h := congrArg (fun A => S⁻¹ * A) z
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ inv, one_mul,mul_zero] at h
    exact sub_eq_zero.mp h
  by_cases h : c-1 = 0
  · rw [sub_eq_zero.mp h, one_smul] at hc
    have he : Mᵀ * S = S * (1-N) := by
      have hn' : M * (1-N) = 1 := by rw [mul_sub,mul_one,hm];simp [N]
      calc
        _ = Mᵀ * S * (M * (1-N)) := by rw [hn',mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,hc]
    have skew : S*N = -(S*N)ᵀ := by
      rw [transpose_mul,hs,show Nᵀ = Mᵀ-1 by simp [N], sub_mul, he,Matrix.mul_sub S 1 N,
        one_mul,mul_one]
      abel
    have hz : N.det = 0 := by
      have hz' := congrArg Matrix.det hn
      rw [det_mul,det_zero] at hz'
      exact mul_self_eq_zero.mp hz'
    have de : (S*N).det = 0 := by rw [det_mul,hz,mul_zero]
    apply zero
    rw [skew_matrix (S*N) skew]
    rw [skew_matrix (S*N) skew, Matrix.det_smul, area_det, mul_one] at de
    rw [eq_zero_of_pow_eq_zero de,zero_smul]
  · exact zero ((smul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left h)).resolve_left h)

omit [CharZero F] in
/-- Central Rosati traces give scalar adjoints in a split factor. -/
theorem scalar_adjoint (h : ∀ d e, Commute (d + J d) e)
    (ρ : D →+* Two F) (hs : Submodule.span F (Set.range ρ) = ⊤)
    (B : Two F) (hb : ∀ d, (ρ d)ᵀ * B = B * ρ (J d))
    (X : Two F) : ∃ c : F, Xᵀ * B + B * X = c • B := by
  have hm : X ∈ Submodule.span F (Set.range ρ) := by rw [hs]; exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨d,rfl⟩ := hy
    have hc (Y : Two F) : Commute Y (ρ (d + J d)) := by
      have hm : Y ∈ Submodule.span F (Set.range ρ) := by rw [hs]; exact Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨e,rfl⟩ := hy
        exact ((h d e).symm.map ρ)
      | zero => exact Commute.zero_left _
      | add _ _ _ _ hx hy => exact hx.add_left hy
      | smul c _ _ hx => exact hx.smul_left c
    obtain ⟨c,hc'⟩ := Matrix.mem_range_scalar_of_commute_single
      (M := ρ (d+J d)) (fun i j _ => hc _)
    have he : Matrix.scalar (Fin 2) c = c • (1 : Two F) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.scalar_apply,h]
    refine ⟨c, ?_⟩
    rw [hb, add_comm, ← mul_add, ← map_add, ← hc', he, Matrix.mul_smul, mul_one]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    refine ⟨c+d,?_⟩
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hc,hd,add_smul]
  | smul a x _ hx =>
    obtain ⟨c,hc⟩ := hx
    refine ⟨a*c,?_⟩
    rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,←smul_add,hc,smul_smul]

omit [CharZero F] in
theorem skew_of_scalar (B : Two F)
    (hs : ∀ X : Two F, ∃ c : F, Xᵀ * B + B * X = c • B) : B = -Bᵀ := by
  obtain ⟨a,ha⟩ := hs !![0,1;0,0]
  obtain ⟨b,hb⟩ := hs !![0,0;1,0]
  have ea (i j : Fin 2) := congrArg (fun M : Two F => M i j) ha
  have eb (i j : Fin 2) := congrArg (fun M : Two F => M i j) hb
  have e₁ := ea 0 0
  have e₂ := ea 0 1
  have e₃ := ea 1 0
  have e₄ := ea 1 1
  have e₅ := eb 1 1
  have e₆ := eb 1 0
  simp [Matrix.mul_apply,Fin.sum_univ_two] at e₁ e₂ e₃ e₄ e₅ e₆
  have h₀ : B 0 0 = 0 := by
    by_cases h : a = 0
    · simpa [h] using e₂
    · exact e₁.resolve_left h
  have h₁ : B 1 1 = 0 := by
    by_cases h : b = 0
    · simpa [h] using e₆
    · exact e₅.resolve_left h
  rw [h₁,mul_zero] at e₄
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁] <;> linear_combination e₄

/-- Restriction of an alternating pairing to one split isotypic component,
written in multiplicity coordinates. The adjoint identity is tested on D. -/
structure Block (D F : Type) [Ring D] [Field F] (J : D → D) where
  ρ : D →+* Two F
  span : Submodule.span F (Set.range ρ) = ⊤
  B : Fin 2 → Fin 2 → Two F
  skew : ∀ i j, B i j = -(B j i)ᵀ
  pairing : ∀ i j d, (ρ d)ᵀ * B i j = B i j * ρ (J d)
  nondeg : ∀ x : Fin 2 → Fin 2 → F, (∀ i, ∑ j, B i j *ᵥ x j = 0) → x = 0

namespace Block
variable (P : Block D F J)

def gram : Two F := fun i j => P.B i j 0 1

def Similitude (M : Two F) (c : F) : Prop :=
  ∀ i j, (∑ r, ∑ s, (M r i * M s j) • P.B r s) = c • P.B i j

theorem tensor (h : ∀ d e, Commute (d + J d) e) (i j : Fin 2) :
    P.B i j = P.gram i j • area F := by
  apply skew_matrix
  exact skew_of_scalar _ (scalar_adjoint h P.ρ P.span _ (P.pairing i j))

omit [CharZero F] in
theorem symmetric (h : ∀ d e, Commute (d + J d) e) : P.gramᵀ = P.gram := by
  ext i j
  change P.B j i 0 1 = P.B i j 0 1
  rw [P.skew j i]
  have hx := skew_of_scalar _ (scalar_adjoint h P.ρ P.span _ (P.pairing i j))
  rw [←hx]

theorem nonzero (h : ∀ d e, Commute (d + J d) e) : P.gram.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let x : Fin 2 → Fin 2 → F := fun j => v j • ![1,0]
  have hx : x = 0 := by
    apply P.nondeg
    intro i
    have he : ∑ j, P.gram i j * v j = 0 := congrFun hz i
    calc
      _ = ∑ j, (P.gram i j * v j) • ((area F) *ᵥ ![1,0]) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [P.tensor h, Matrix.smul_mulVec]
        dsimp only [x]
        rw [Matrix.mulVec_smul,smul_smul]
      _ = 0 := by rw [← Finset.sum_smul, he,zero_smul]
  apply hv
  ext i
  simpa [x] using congrFun (congrFun hx i) 0

omit [CharZero F] in
theorem gram_similitude {M : Two F} {c : F} (hm : P.Similitude M c) :
    Mᵀ * P.gram * M = c • P.gram := by
  ext i j
  have h := congrArg (fun B : Two F => B 0 1) (hm i j)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,Finset.mul_sum,Matrix.smul_apply,
    smul_eq_mul,gram]
  convert h using 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem unipotent_eq_one (h : ∀ d e, Commute (d + J d) e)
    {M : Two F} {c : F} (hm : P.Similitude M c) (hu : (M-1)^2 = 0) : M = 1 :=
  no_unipotent P.gram M c (P.symmetric h) (P.nonzero h) (P.gram_similitude hm) hu

end Block
end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.Block.unipotent_eq_one
#print axioms NumberFieldES.Definite.RealData.central
