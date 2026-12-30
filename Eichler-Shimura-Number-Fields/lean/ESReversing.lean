import ESCyclotomic

/-! A reversing element gives the symbol algebra and a scalar Frobenius power. -/
set_option autoImplicit false
open Module Matrix QuaternionAlgebra
noncomputable section
namespace NumberFieldES.Block

variable {Γ Ω E R : Type*} [Group Γ] [Finite Γ] [Field Ω] [CharZero Ω]
  [Field E] [CharZero E] [Ring R] [Nontrivial R] [Algebra E R] [Algebra E Ω]

omit [CharZero Ω] in
theorem quadratic (Y : Mat Ω) :
    Y * Y + algebraMap Ω (Mat Ω) Y.det = Y.trace • Y := by
  have he : Y + Y.adjugate = Y.trace • (1 : Mat Ω) := by
    rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  have h := congrArg (fun A ↦ Y * A) he
  rwa [mul_add, Matrix.mul_adjugate, mul_smul_comm, mul_one,
    ← Algebra.algebraMap_eq_smul_one] at h

omit [CharZero Ω] in
theorem faithful_base (r : R →ₐ[E] Mat Ω)
    (hb : Function.Injective (r.toLinearMap.liftBaseChange Ω)) : Function.Injective r := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨t,ht,he⟩ := scalar_descent r hb x 0 (by rw [hx, zero_smul])
  have hz : t = 0 := (algebraMap E Ω).injective (ht.trans (map_zero _).symm)
  rw [he, hz, map_zero]

omit [CharZero E] [Nontrivial R] in
theorem reversing_square (r : R →ₐ[E] Mat Ω) (hi : Function.Injective r)
    (y z : R) (hz : z ≠ 0) (hyz : y*z = -(z*y)) (c : ℕ)
    (hc : (c : Ω) ≠ 0) (hd : (r y).det = c) :
    y*y = algebraMap E R (-(c : E)) := by
  have hu : IsUnit (r y) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hd.symm ▸ hc))
  have hn : r z ≠ 0 := (map_ne_zero_iff _ hi).mpr hz
  have ha : r y * r z = -(r z * r y) := by rw [← map_mul, hyz, map_neg, map_mul]
  have h := (NumberFieldES.Linear.swapping_square _ _ hu hn ha _ _ (quadratic (r y))).2
  apply hi
  rw [map_mul, h, hd, map_natCast, map_neg, map_natCast, map_neg, map_natCast]

omit [CharZero E] [Nontrivial R] [Finite Γ] in
theorem difference_square (X : Γ →* R) (x : Γ) (t : E)
    (he : X x + X x⁻¹ = algebraMap E R t) :
    (X x - X x⁻¹) * (X x - X x⁻¹) = algebraMap E R (t^2 - 4) := by
  rw [map_sub, map_pow, map_ofNat, ← he, pow_two, sub_mul, mul_sub, mul_sub,
    add_mul, mul_add, mul_add, ← map_mul X x x⁻¹, ← map_mul X x⁻¹ x,
    mul_inv_cancel, inv_mul_cancel, map_one]
  rw [show (4 : R) = 1+1+1+1 by norm_num]
  abel

omit [CharZero E] [Nontrivial R] [Finite Γ] in
theorem reverse_difference (X : Γ →* R) (x : Γ) (y : R)
    (h : y * X x = X x⁻¹ * y) :
    y * (X x - X x⁻¹) = -((X x - X x⁻¹) * y) := by
  have hh : X x * y = y * X x⁻¹ := by
    calc
      _ = X x * (y * X x) * X x⁻¹ := by
        rw [mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = _ := by rw [h, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [mul_sub, sub_mul, h, hh, neg_sub]


omit [CharZero E] [CharZero Ω] [Nontrivial R] in
theorem scalar_square (r : R →ₐ[E] Mat Ω) (hi : Function.Injective r)
    (j : R) (q b : ℕ) (hd : (r j).det = q)
    (h : ∃ s : Ω, r (j^b) = s • (1 : Mat Ω)) :
    j^(2*b) = (q : R)^b := by
  obtain ⟨s,hs⟩ := h
  have he := congrArg Matrix.det hs
  rw [map_pow, Matrix.det_pow, hd, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one] at he
  apply hi
  rw [Nat.mul_comm 2, pow_mul, map_pow, hs, pow_two, smul_mul_assoc, mul_smul_comm,
    mul_one, smul_smul, ← pow_two, ← he, ← Algebra.algebraMap_eq_smul_one,
    map_pow, map_natCast, map_pow, map_natCast]

omit [CharZero E] in
theorem central_power {a b : E} (r : R →ₐ[E] Mat Ω)
    (hi : Function.Injective r) (Q : QuaternionAlgebra.Basis R a 0 b)
    (ha : a ≠ 0) (hb : b ≠ 0) (j : R) (q k : ℕ) (hd : (r j).det = q)
    (hc : ∀ u, Commute u (j^k)) : j^(2*k) = (q : R)^k := by
  let Q' : QuaternionAlgebra.Basis (Mat Ω) (algebraMap E Ω a) 0 (algebraMap E Ω b) :=
    { i := r Q.i
      j := r Q.j
      k := r Q.k
      i_mul_i := by
        rw [← map_mul, Q.i_mul_i, zero_smul, add_zero, map_smul, map_one, zero_smul, add_zero,
          algebraMap_smul]
      j_mul_j := by rw [← map_mul, Q.j_mul_j, map_smul, map_one, algebraMap_smul]
      i_mul_j := by rw [← map_mul, Q.i_mul_j]
      j_mul_i := by rw [← map_mul, Q.j_mul_i, zero_smul, map_sub, map_zero, zero_smul] }
  apply scalar_square r hi j q k hd
  exact block_scalar Q' ((map_ne_zero_iff _ (algebraMap E Ω).injective).mpr ha)
    ((map_ne_zero_iff _ (algebraMap E Ω).injective).mpr hb) (r (j^k))
    ((hc Q.i).map r) ((hc Q.j).map r)

variable [IsAlgClosed Ω]

/-- The two algebraic outputs needed before the use of Tate's finite-field theorem. -/
theorem reversing_pair (r : R →ₐ[E] Mat Ω)
    (hb : Function.Injective (r.toLinearMap.liftBaseChange Ω)) (X : Γ →* R)
    (hi : Function.Injective (fun x ↦ r (X x))) (hd : ∀ x, (r (X x)).det = 1)
    (x : Γ) (y j : R) (q k c : ℕ) (hq : (r j).det = q) (hk : ∀ u, Commute u (j^k))
    (hc : c ≠ 0) (hy : (r y).det = c) (hn : 2 < orderOf x)
    (hr : y * X x = X x⁻¹ * y) :
    j^(2*k) = (q : R)^k ∧
    ∃ (t : E) (ζ : Ω), IsPrimitiveRoot ζ (orderOf x) ∧
      algebraMap E Ω t = ζ + ζ⁻¹ ∧ t ^ 2 - 4 ≠ 0 ∧
      ∃ Q : QuaternionAlgebra.Basis R (t^2 - 4) 0 (-(c : E)),
        Q.i = X x - X x⁻¹ ∧ Q.j = y ∧ Function.Injective Q.liftHom := by
  obtain ⟨t, ζ, hζ, ht, he⟩ := cyclotomic_trace r hb X hi hd x
  have ha := discriminant_ne_zero hn hζ ht
  have hb' : -(c : E) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hc)
  have hz : X x - X x⁻¹ ≠ 0 := by
    intro h
    have h' := difference_square X x t he
    rw [h, zero_mul] at h'
    exact ha ((algebraMap E R).injective (h'.symm.trans (map_zero _).symm))
  have hrev := reverse_difference X x y hr
  have hsq := reversing_square r (faithful_base r hb) y _ hz hrev c (Nat.cast_ne_zero.mpr hc) hy
  let Q : QuaternionAlgebra.Basis R (t^2 - 4) 0 (-(c : E)) :=
    { i := X x - X x⁻¹
      j := y
      k := (X x - X x⁻¹) * y
      i_mul_i := by rw [difference_square X x t he, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
      j_mul_j := by rw [hsq, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [zero_smul, zero_sub, hrev] }
  exact ⟨central_power r (faithful_base r hb) Q ha hb' j q k hq hk,
    t, ζ, hζ, ht, ha, Q, rfl, rfl, faithful_quaternion Q ha hb'⟩
end NumberFieldES.Block
