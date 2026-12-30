import ESBrauer
import QCSA01

/-! The symbol over the maximal real subfield is the cyclic algebra in Lemma 4. -/

set_option autoImplicit false
open NumberField NumberField.IsCMField NumberFieldES.Block
namespace NumberFieldES.Brauer
noncomputable section

private theorem gal_smul {F K : Type} [Field F] [Field K] [Algebra F K]
    (σ : Gal(K/F)) (r : F) (x : K) : σ (r • x) = r • σ x := by
  rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, Algebra.smul_def]

/-- A nonzero anti-invariant element generates the quadratic extension.
The coordinates are chosen so that conjugation negates the second one. -/
theorem quadratic_coordinates {F K : Type} [Field F] [Field K] [CharZero K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (σ : Gal(K/F))
    {a : F} {z : K} (hz : z ≠ 0) (hσ : σ z = -z)
    (hsq : z * z = algebraMap F K a) :
    ∃ e : QuadraticAlgebra F a 0 ≃ₐ[F] K, ∀ u, e u = u.re • 1 + u.im • z := by
  have h : z * z = a • (1 : K) + (0 : F) • z := by
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, hsq]
  let g : QuadraticAlgebra F a 0 →ₐ[F] K := QuadraticAlgebra.lift ⟨z, h⟩
  have hginj : Function.Injective g := by
    apply (QuadraticAlgebra.lift_injective_iff h).2
    rw [LinearIndependent.pair_iff]
    intro s t he
    have he' := congrArg σ he
    rw [map_add, gal_smul, map_one, gal_smul, hσ, smul_neg, map_zero] at he'
    have hneg : t • z = -(t • z) := add_left_cancel (he.trans he'.symm)
    have hz' : (2 : K) * (t • z) = 0 := by
      rw [two_mul]
      exact neg_eq_iff_add_eq_zero.mp hneg.symm
    have ht := (smul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (by norm_num))).resolve_right hz
    rw [ht, zero_smul, add_zero] at he
    exact ⟨(smul_eq_zero.mp he).resolve_right one_ne_zero, ht⟩
  have hd : Module.finrank F (QuadraticAlgebra F a 0) = Module.finrank F K := by
    rw [QuadraticAlgebra.finrank_eq_two, Algebra.IsQuadraticExtension.finrank_eq_two]
  have hgsurj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := g.toLinearMap)).1 hginj
  exact ⟨AlgEquiv.ofBijective g ⟨hginj, hgsurj⟩, fun _ => rfl⟩

/-- In an arbitrary quaternion presentation with zero middle coefficient,
the second generator acts by the involution of the first quadratic algebra. -/
theorem quaternion_intertwining {F K A : Type} [Field F] [Field K] [CharZero K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] [Ring A] [Algebra F A]
    (σ : Gal(K/F)) {a b : F} {z : K} (hz : z ≠ 0) (hσ : σ z = -z)
    (hsq : z * z = algebraMap F K a) (q : QuaternionAlgebra.Basis A a 0 b) :
    ∃ i : K →ₐ[F] A, ∀ x, q.j * i x = i (σ x) * q.j := by
  obtain ⟨e, he⟩ := quadratic_coordinates σ hz hσ hsq
  let g : QuadraticAlgebra F a 0 →ₐ[F] A := QuadraticAlgebra.lift ⟨q.i, q.i_mul_i⟩
  let i := g.comp e.symm.toAlgHom
  have hi (u : QuadraticAlgebra F a 0) : i (e u) = u.re • 1 + u.im • q.i := by
    change g (e.symm (e u)) = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨i, ?_⟩
  intro x
  obtain ⟨u, rfl⟩ := e.surjective x
  have hc : σ (e u) = e ⟨u.re, -u.im⟩ := by
    rw [he, he, map_add, gal_smul, map_one, gal_smul, hσ, smul_neg]
    simp
  rw [hc, hi, hi]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    q.j_mul_i, q.i_mul_j, zero_smul, zero_sub, smul_neg, neg_smul, neg_mul]

variable (L : Type) [Field L] [NumberField L]
local notation3 "T" => maximalRealSubfield L
variable {n : ℕ}

omit [NumberField L] in
theorem root_difference_ne_zero (hn : 2 < n) {l : L} (hl : IsPrimitiveRoot l n) :
    l - l⁻¹ ≠ 0 := by
  have hl0 := hl.ne_zero (show n ≠ 0 by omega)
  intro h
  have he : l ^ 2 = 1 := by
    rw [pow_two]
    nth_rw 1 [sub_eq_zero.mp h]
    exact inv_mul_cancel₀ hl0
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hn) ((hl.pow_eq_one_iff_dvd _).1 he)

theorem root_difference_sq (hn : 2 < n) {l : L} (hl : IsPrimitiveRoot l n)
    {s : T} (hs : (s : L) = l + l⁻¹) :
    (l - l⁻¹) * (l - l⁻¹) = algebraMap T L (s ^ 2 - 4) := by
  have hl0 := hl.ne_zero (show n ≠ 0 by omega)
  rw [map_sub, map_pow, map_ofNat]
  change _ = (s : L) ^ 2 - 4
  rw [hs]
  linear_combination -4 * (mul_inv_cancel₀ hl0)

theorem symbol_nonzero (hn : 2 < n) {l : L} (hl : IsPrimitiveRoot l n)
    {s : T} (hs : (s : L) = l + l⁻¹) : s ^ 2 - 4 ≠ 0 := by
  have hz := root_difference_ne_zero L hn hl
  intro h
  have he := root_difference_sq L hn hl hs
  rw [h, map_zero] at he
  exact (mul_ne_zero hz hz) he

/-- The symbol (s²−4,−c) has cyclic presentation (L/T,−c).
Here s is the image of the cyclotomic trace. -/
theorem symbol_cyclic [IsCyclotomicExtension {n} ℚ L]
    (hn : 2 < n) {l : L} (hl : IsPrimitiveRoot l n)
    {s : T} (hs : (s : L) = l + l⁻¹) {c : ℕ} (ha : s ^ 2 - 4 ≠ 0) (hb : -(c : T) ≠ 0) :
    CyclicPresentation L (symbolCSA (s ^ 2 - 4) (-(c : T)) ha hb) c := by
  have : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {n}) ⟨n, rfl, hn⟩
  let φ : L →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hcl : complexConj L l = l⁻¹ := by
    apply φ.injective
    rw [complexEmbedding_complexConj, map_inv₀,
      Complex.inv_eq_conj ((hl.map_of_injective φ.injective).norm'_eq_one (by omega))]
  have hc : complexConj L (l - l⁻¹) = -(l - l⁻¹) := by
    rw [map_sub, map_inv₀, hcl, inv_inv, neg_sub]
  let Q := QuaternionAlgebra T (s ^ 2 - 4) 0 (-(c : T))
  let q : QuaternionAlgebra.Basis Q (s ^ 2 - 4) 0 (-(c : T)) := QuaternionAlgebra.Basis.self T
  obtain ⟨i, hi⟩ := quaternion_intertwining (complexConj L) (root_difference_ne_zero L hn hl)
    hc (root_difference_sq L hn hl hs) q
  refine ⟨symbol_rank _ _ ha hb, complexConj L, i, q.j, complexConj_ne_one L, ?_, hi⟩
  change q.j * q.j = -(c : Q)
  rw [q.j_mul_j, ← Algebra.algebraMap_eq_smul_one, map_neg, map_natCast]

end
end NumberFieldES.Brauer

#print axioms NumberFieldES.Brauer.symbol_nonzero
#print axioms NumberFieldES.Brauer.symbol_cyclic
