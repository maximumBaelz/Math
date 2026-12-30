import Algebra

/-! An explicit quaternion subalgebra and the centralizer of a two-dimensional block. -/
set_option autoImplicit false
open Module Matrix QuaternionAlgebra
open scoped TensorProduct
noncomputable section
namespace NumberFieldES.Block

variable {E R : Type*} [Field E] [CharZero E] [Ring R] [Nontrivial R] [Algebra E R]

include E in
private lemma separate (u a b : R) (hu : IsUnit u)
    (ha : u * a = a * u) (hb : u * b = -(b * u)) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have he : a = -b := eq_neg_of_add_eq_zero_left hab
  rw [he, mul_neg, neg_mul, neg_inj] at ha
  have h2 : (2 : E) • (b * u) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hb.symm.trans ha
  have hz : b * u = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hz' : b = 0 := hu.mul_left_inj.mp (hz.trans (zero_mul _).symm)
  exact ⟨by simpa [hz'] using he, hz'⟩

private lemma line (i j : R) (hi : IsUnit i) (hj : IsUnit j) (hc : j*i = -(i*j))
    (a b : E) (he : algebraMap E R a + b • i = 0) : a = 0 ∧ b = 0 := by
  have h := separate (E := E) j (algebraMap E R a) (b • i) hj (Algebra.commutes a j).symm
    (by rw [mul_smul_comm, smul_mul_assoc, hc, smul_neg]) he
  exact ⟨(map_eq_zero_iff _ (algebraMap E R).injective).mp h.1,
    (smul_eq_zero.mp h.2).resolve_right hi.ne_zero⟩

/-- No simplicity theorem is assumed. Two sign decompositions give independence
of the four standard quaternionic vectors. -/
theorem faithful_quaternion {a b : E} (Q : QuaternionAlgebra.Basis R a 0 b)
    (ha : a ≠ 0) (hb : b ≠ 0) : Function.Injective Q.liftHom := by
  have hi : IsUnit Q.i := by
    have hu : IsUnit (Q.i ^ 2) := by
      rw [pow_two, Q.i_mul_i, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
      exact (isUnit_iff_ne_zero.mpr ha).map (algebraMap E R)
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu
  have hj : IsUnit Q.j := by
    have hu : IsUnit (Q.j ^ 2) := by
      rw [pow_two, Q.j_mul_j, ← Algebra.algebraMap_eq_smul_one]
      exact (isUnit_iff_ne_zero.mpr hb).map (algebraMap E R)
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hu
  have hij : Q.j * Q.i = -(Q.i * Q.j) := by
    rw [Q.j_mul_i, zero_smul, zero_sub, Q.i_mul_j]
  let L := fun (r s : E) ↦ algebraMap E R r + s • Q.i
  have hl (r s : E) : Q.i * L r s = L r s * Q.i := by
    dsimp [L]
    rw [mul_add, add_mul, Algebra.commutes, mul_smul_comm, smul_mul_assoc]
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change Q.lift x = 0 at hx
  have he : L x.re x.imI + L x.imJ x.imK * Q.j = 0 := by
    dsimp [L]
    rwa [add_mul, Algebra.algebraMap_eq_smul_one (R := E) (A := R) x.imJ,
      smul_mul_assoc, one_mul, smul_mul_assoc, Q.i_mul_j, ← add_assoc]
  have h := separate (E := E) Q.i (L x.re x.imI) (L x.imJ x.imK * Q.j) hi (hl _ _) (by
    rw [← mul_assoc, hl, mul_assoc, mul_assoc, hij, mul_neg, neg_neg]) he
  obtain ⟨h₁,h₂⟩ := line Q.i Q.j hi hj hij _ _ h.1
  obtain ⟨h₃,h₄⟩ := line Q.i Q.j hi hj hij x.imJ x.imK
    (hj.mul_left_inj.mp (h.2.trans (zero_mul Q.j).symm))
  ext <;> simp [h₁,h₂,h₃,h₄]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- The image of the four-dimensional algebra fills the entire block. -/
theorem full_block {a b : E} (Q : QuaternionAlgebra.Basis (Mat E) a 0 b)
    (ha : a ≠ 0) (hb : b ≠ 0) : Function.Bijective Q.liftHom := by
  have h := faithful_quaternion Q ha hb
  have he : finrank E (QuaternionAlgebra E a 0 b) = finrank E (Mat E) := by
    simp [QuaternionAlgebra.finrank_eq_four, Mat, Module.finrank_matrix]
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
    (f := Q.liftHom.toLinearMap)).mp h⟩

theorem block_scalar {a b : E} (Q : QuaternionAlgebra.Basis (Mat E) a 0 b)
    (ha : a ≠ 0) (hb : b ≠ 0) (B : Mat E)
    (hi : Commute Q.i B) (hj : Commute Q.j B) : ∃ s : E, B = s • (1 : Mat E) := by
  simp_rw [← Algebra.algebraMap_eq_smul_one]
  apply (Algebra.IsCentral.mem_center_iff E).mp
  apply Subalgebra.mem_center_iff.mpr
  intro M
  obtain ⟨x, rfl⟩ := (full_block Q ha hb).2 M
  have hk : Commute Q.k B := Q.i_mul_j ▸ hi.mul_left hj
  exact ((Commute.add_left (Algebra.commutes x.re B) (hi.smul_left x.imI)).add_left
      (hj.smul_left x.imJ)).add_left (hk.smul_left x.imK)

variable {Ω : Type*} [Field Ω] [Algebra E Ω]

/-- Descend a block scalar along an injective scalar-extended representation. -/
theorem scalar_descent (ρ : R →ₐ[E] Mat Ω)
    (hi : Function.Injective (ρ.toLinearMap.liftBaseChange Ω)) (x : R)
    (s : Ω) (hs : ρ x = s • (1 : Mat Ω)) :
    ∃ t : E, algebraMap E Ω t = s ∧ x = algebraMap E R t := by
  have ht : (1 : Ω) ⊗ₜ[E] x = s ⊗ₜ[E] (1 : R) := by
    apply hi
    simp only [LinearMap.liftBaseChange_tmul, one_smul, AlgHom.toLinearMap_apply,
      map_one, hs]
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1 : R) ≠ 0)
  have descend (l : R →ₗ[E] E) : algebraMap E Ω (l x) = s * algebraMap E Ω (l 1) := by
    have hh := congrArg (((Algebra.linearMap E Ω).comp l).liftBaseChange Ω) ht
    simpa [smul_eq_mul] using hh
  have e : algebraMap E Ω (f x) = s := by simpa [hf] using descend f
  refine ⟨f x, e, ?_⟩
  by_contra hn
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one E (sub_ne_zero.mpr hn)
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at hl
  have hl' := congrArg (algebraMap E Ω) hl
  rw [map_sub, map_mul, map_one (algebraMap E Ω), descend l, e, sub_self] at hl'
  exact zero_ne_one hl'
end NumberFieldES.Block
