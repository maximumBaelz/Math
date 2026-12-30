import Def03

/-!
A positive rational trace pairing forces self-adjoint elements to have
scalar image in the Hamilton quaternions. This proof uses an orthogonal
rational basis, with no positivity assumption on a chosen real factor.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace NumberFieldES.Definite
variable {D : Type} [DivisionRing D] [CharZero D] [FiniteDimensional ℚ D]
open Module

theorem scalar_of_selfadjoint (r : D →+* Quaternion ℝ)
    (B : LinearMap.BilinForm ℚ D) (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (d : D) (hd : ∀ x y, B (d*x) y = B x (d*y)) :
    star (r d) = r d := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hl : LinearMap.IsSymm B := ⟨fun x y => hs.eq x y⟩
  obtain ⟨b,ho⟩ := LinearMap.BilinForm.exists_orthogonal_basis hl
  let I := Fin (finrank ℚ D)
  let _ : Nonempty I := ⟨⟨0, Module.finrank_pos⟩⟩
  let n (i : I) := B (b i) (b i)
  let q (i : I) := r (b i)
  let A (i j : I) := (b.repr (d * b i)) j
  have pn (i : I) : 0 < n i := hp _ (b.ne_zero i)
  have get (x : D) (i : I) : B x (b i) = b.repr x i * n i := by
    nth_rw 1 [← b.sum_repr x]
    rw [map_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
    · simp [n]
    · intro j _ hj
      have hh : B (b j) (b i) = 0 := ho hj
      simp [hh]
    · simp
  have sym (i j : I) : A i j * n j = A j i * n i := by
    dsimp only [A]
    rw [← get, ← get, hd, hs.eq]
  let w (i : I) : ℝ := (n i : ℝ)⁻¹
  have ws (i j : I) : w i * (A i j : ℝ) = w j * (A j i : ℝ) := by
    have hi : (n i : ℝ) ≠ 0 := by exact_mod_cast (pn i).ne'
    have hj : (n j : ℝ) ≠ 0 := by exact_mod_cast (pn j).ne'
    dsimp only [w]
    field_simp
    rw [mul_comm (n i : ℝ)]
    exact_mod_cast sym i j
  have expand (i : I) : r d * q i = ∑ j : I, (A i j : ℝ) • q j := by
    unfold q
    rw [←map_mul]
    nth_rw 1 [← b.sum_repr (d*b i)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Rat.smul_def,map_mul,map_ratCast,← Quaternion.coe_mul_eq_smul,
      Quaternion.coe_ratCast]
  let a := ∑ i : I, w i * Quaternion.normSq (q i)
  have ha : 0 < a := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    apply mul_pos (inv_pos.mpr (by exact_mod_cast pn i))
    have hq : q i ≠ 0 := fun he => (b.ne_zero i) (r.injective (he.trans (map_zero r).symm))
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hq).symm
  have expr : a • r d = ∑ i : I, ∑ j : I,
      (w i * (A i j : ℝ)) • (q j * star (q i)) := by
    unfold a
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_smul, ← Quaternion.mul_coe_eq_smul (Quaternion.normSq (q i)) (r d),
      ← Quaternion.self_mul_star,
      ← mul_assoc, expand, Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mul_assoc, smul_smul]
  apply smul_right_injective _ ha.ne'
  change a • star (r d) = a • r d
  rw [←Quaternion.star_smul, expr, star_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Quaternion.star_smul,star_mul,star_star,ws]

theorem central_of_positive (r : D →+* Quaternion ℝ)
    (B : LinearMap.BilinForm ℚ D) (hs : B.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    {J : D → D} (hinv : ∀ d, J (J d) = d)
    (hadj : ∀ d x y, B (d*x) y = B x (J d*y)) :
    ∀ d e, Commute (d + J d) e := by
  intro d e
  have hx : star (r (d + J d)) = r (d + J d) :=
    scalar_of_selfadjoint r B hs hp _ (by
      intro x y
      rw [add_mul,add_mul,map_add,LinearMap.add_apply,map_add,hadj,hadj,hinv,add_comm])
  apply r.injective
  rw [map_mul,map_mul,Quaternion.star_eq_self.mp hx]
  exact Quaternion.coe_commutes _ _

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.central_of_positive
