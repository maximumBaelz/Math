import ESBadEuler
import ESTameBlock
import ESMatrixInertia
import WDRead02

/-!
# Matching the prime in a local parameter with the geometric block

The choice of an isomorphism of algebraic closures can take the prime
of the local parameter to the prime used for the geometric action.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace NumberFieldES.Frobenius

open NumberField
open scoped Pointwise

/-- One may align any two chosen primes over the same finite place. -/
theorem align_prime {K L Ω : Type*} [Field K] [NumberField K] [Field L] [Field Ω]
    [Algebra K L] [IsGalois K L] [Algebra K Ω] (c : L ≃ₐ[K] Ω)
    {P : Ideal (𝓞 L)} {Q : Ideal (𝓞 Ω)} [P.IsMaximal] [Q.IsMaximal]
    (h : P.under (𝓞 K) = Q.under (𝓞 K)) :
    ∃ e : L ≃ₐ[K] Ω, P = pullPrime e Q := by
  let _ : TopologicalSpace (𝓞 L) := ⊥
  let _ : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  let _ : ContinuousSMul Gal(L/K) (𝓞 L) := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro z
    have he : (MulAction.stabilizer Gal(L/K) z : Set Gal(L/K)) =
        (MulAction.stabilizer Gal(L/K) z.val : Set Gal(L/K)) := by
      ext g
      change g • z = z ↔ g z.val = z.val
      exact ⟨fun h' => congrArg RingOfIntegers.val h', fun h' => RingOfIntegers.ext h'⟩
    rw [he]
    exact stabilizer_isOpen_of_isIntegral (K := K) z.val
  let _ : SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L) := by
    constructor
    intro g z w
    apply RingOfIntegers.ext
    change g (algebraMap K L z.val * w.val) = algebraMap K L z.val * g w.val
    rw [map_mul, AlgEquiv.commutes]
  let _ : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
    constructor
    intro b hb
    have he : b.val ∈ (⊥ : IntermediateField K L) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr
        (fun g _ => congrArg RingOfIntegers.val (hb g))
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp he
    have hi : IsIntegral ℤ z := by
      rw [← isIntegral_algebraMap_iff (B := L), hz]
      exact b.property
    exact ⟨⟨z, hi⟩, RingOfIntegers.ext hz⟩
  let R := pullPrime c Q
  have hR : R.IsMaximal := by unfold R pullPrime; infer_instance
  have hov : P.under (𝓞 K) = R.under (𝓞 K) := by
    rw [h]
    ext z
    change algebraMap (𝓞 K) (𝓞 Ω) z ∈ Q ↔
      RingOfIntegers.mapAlgEquiv c (algebraMap (𝓞 K) (𝓞 L) z) ∈ Q
    rw [AlgEquiv.commutes]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(L/K)) P R hov
  refine ⟨g.trans c, ?_⟩
  ext z
  change z ∈ P ↔ g • z ∈ R
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

end NumberFieldES.Frobenius

namespace NumberFieldES.Conductor

open NumberField Matrix
open CharactersWithLocalConditions (Fld Qb Zb G)
open WeilDeligneTheory (Pt LocalInertiaGroup)

variable (k : Fld) (P : Ideal Zb)

/-- Restriction of scalars identifies the two inertia conventions of gln. -/
def inertiaMap : LocalInertiaGroup k P →* P.inertia Gal(Qb/k) where
  toFun g := ⟨k.fixingSubgroupEquiv ⟨g.val, g.property.2⟩,
    Ideal.mem_inertia.mpr fun z => Ideal.mem_inertia.mp g.property.1 z⟩
  map_one' := Subtype.ext (map_one k.fixingSubgroupEquiv)
  map_mul' g h := Subtype.ext (map_mul k.fixingSubgroupEquiv
    ⟨g.val, g.property.2⟩ ⟨h.val, h.property.2⟩)

theorem onto_inertiaMap : Function.Surjective (inertiaMap k P) := by
  intro u
  let b := k.fixingSubgroupEquiv.symm u.val
  have hb : b.val ∈ P.inertia G := Ideal.mem_inertia.mpr fun z =>
    Ideal.mem_inertia.mp u.property z
  exact ⟨⟨b.val, hb, b.property⟩, Subtype.ext (k.fixingSubgroupEquiv.apply_symm_apply _)⟩

end NumberFieldES.Conductor

namespace NumberFieldES.GoodReduction.GeometricPlace

open NumberField Matrix
open CharactersWithLocalConditions (Fld Qb G Zb)
open MainClauses.AbelianCuspForms (Rep)
open MainClauses.ArithmeticGeometry.AbelianModularity
open WeilDeligneTheory (Pt LocalInertiaGroup)
open FontaineMazurTheory.Automorphy.CMFields
open NumberFieldES.Frobenius NumberFieldES.Conductor

variable {k : Fld} [NumberField k] {E : Type} [Field E] [NumberField E]
    {A : InertiaData.{0,0} k} {v : Place k} (B : GeometricPlace E A v)
    {ℓ : ℕ} [Fact ℓ.Prime] {t : Rep k ℓ 2}

/-- Choose the comparison of algebraic closures at the prescribed prime. -/
theorem aligned_block (hb : B.IsBlock t) (P : Ideal Zb) [P.IsMaximal]
    (ov : P.under (𝓞 k) = v.asIdeal) :
    ∃ c : Qb ≃ₐ[k] AlgebraicClosure k, B.MatchesAt c t P := by
  let _ : IsGalois ℚ Qb := Ramification.absolute_galois
  let _ : IsGalois k Qb := IsGalois.tower_top_of_isGalois ℚ k Qb
  obtain ⟨c⟩ := closure_choice ℚ k
  have hP := (A.prime v).property.1
  have hov := (A.prime v).property.2
  obtain ⟨e, he⟩ := align_prime c (P := P) (Q := (A.prime v).val)
    (ov.trans (Ideal.over_def _ _))
  exact ⟨e, he.symm ▸ B.matches_pull e hb⟩

/-- On inertia the comparison matrix transposes when passing from
the Tate constituent to its dual. -/
theorem dual_matrices {c : Qb ≃ₐ[k] AlgebraicClosure k} {P : Ideal Zb}
    (hm : B.MatchesAt c t P) :
    ∃ (ι : B.Ω →+* PadicAlgCl ℓ) (q : LocalInertiaGroup k P →* A.image v)
      (C : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)),
      Function.Surjective q ∧ IsUnit C ∧ ∀ g : LocalInertiaGroup k P,
        C * matrixOf (cohomology c t.toMonoidHom) g.val =
          ((B.fibre.r (B.fibre.X (q g)⁻¹)).map ι)ᵀ * C := by
  obtain ⟨ι, q, C, hq, hC, hτ⟩ := hm
  refine ⟨ι, q.comp (inertiaMap k P), Cᵀ, hq.comp (onto_inertiaMap k P),
    (Matrix.isUnit_transpose C).mpr hC, ?_⟩
  intro g
  let u := inertiaMap k P g
  have hh := congrArg Matrix.transpose (hτ u⁻¹)
  rw [map_inv, transpose_mul, transpose_mul] at hh
  have he : matrixOf (cohomology c t.toMonoidHom) g.val =
      (cohomology c t.toMonoidHom u.val).val :=
    matrixOf_restrictScalars _ u.val
  rw [he]
  change Cᵀ * ((t (c.autCongr u.val))⁻¹).valᵀ = _
  rw [Subgroup.coe_inv, map_inv, map_inv] at hh
  exact hh

theorem matrix_power {c : Qb ≃ₐ[k] AlgebraicClosure k} {P : Ideal Zb}
    (hm : B.MatchesAt c t P) (g : CharactersWithLocalConditions.G) (hg : g ∈ LocalInertiaGroup k P) :
    matrixOf (cohomology c t.toMonoidHom) g ^ A.order v = 1 := by
  obtain ⟨ι, q, C, _, hC, h⟩ := B.dual_matrices hm
  let u := (q ⟨g, hg⟩)⁻¹
  let T := ((B.fibre.r (B.fibre.X u)).map ι)ᵀ
  have hT : T ^ A.order v = 1 := by
    unfold T InertiaData.order
    rw [← Matrix.transpose_pow, ← RingHom.mapMatrix_apply, ← map_pow, ← map_pow,
      ← map_pow, pow_card_eq_one', map_one, map_one, map_one, Matrix.transpose_one]
  have hi : C * matrixOf (cohomology c t.toMonoidHom) g = T * C := h ⟨g,hg⟩
  have he (n : ℕ) : C * matrixOf (cohomology c t.toMonoidHom) g ^ n = T ^ n * C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, hi, ← mul_assoc]
  apply hC.mul_left_cancel
  rw [he, hT, one_mul, mul_one]

end NumberFieldES.GoodReduction.GeometricPlace

namespace NumberFieldES.GoodReduction.GeometricPlace

open NumberField Matrix
open CharactersWithLocalConditions (Fld Qb G Zb)
open MainClauses.AbelianCuspForms (Rep)
open MainClauses.ArithmeticGeometry.AbelianModularity
open WeilDeligneTheory (Pt LocalInertiaGroup WeilDeligneRep₂ IsAttachedWeilDeligne)
open FontaineMazurTheory.Automorphy.CMFields
open NumberFieldES.Frobenius NumberFieldES.Conductor

variable {x : Pt} [NumberField x.k] {E : Type} [Field E] [NumberField E]
    {A : InertiaData.{0,0} x.k} {v : Place x.k} (B : GeometricPlace E A v)
    {ℓ : ℕ} [Fact ℓ.Prime] {t : Rep x.k ℓ 2}

/-- The attached ℓ-adic parameter has zero monodromy. Transport the
dual matrices across the isomorphism in local-global compatibility. -/
theorem parameter_of_attached {c : Qb ≃ₐ[x.k] AlgebraicClosure x.k}
    (hm : B.MatchesAt c t x.P) (σ : PadicAlgCl ℓ ≃+* ℂ)
    {V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ x.k x.P ℂ 2}
    (ha : IsAttachedWeilDeligne x.k x.P (matrixOf (cohomology c t.toMonoidHom)) V)
    (iso : V.Iso (U.map σ.symm.toRingHom)) : U.N = 0 ∧ B.ParameterBlock x U := by
  let R := cohomology c t.toMonoidHom
  have hp : ∀ g ∈ Conductor.J x, ∃ n : ℕ, 0 < n ∧ matrixOf R g ^ n = 1 :=
    fun g hg => ⟨A.order v, A.order_pos v, B.matrix_power hm g hg⟩
  obtain ⟨hN, he⟩ := inertia_formula ha hp (matrix_inertia_pow R)
  obtain ⟨ι, q, C, hq, hC, h⟩ := B.dual_matrices hm
  obtain ⟨X, hX, hXg⟩ := iso
  let φ := σ.toRingHom
  have hφ (Z : Matrix (Fin 2) (Fin 2) ℂ) :
      φ.mapMatrix (σ.symm.toRingHom.mapMatrix Z) = Z := by
    ext i j
    exact σ.apply_symm_apply _
  constructor
  · have hz : σ.symm.toRingHom.mapMatrix U.N = 0 := by
      apply X.isUnit.mul_right_cancel
      change (U.map σ.symm.toRingHom).N * X.val = _
      rw [← hX, hN, mul_zero, zero_mul]
    rw [← hφ U.N, hz, map_zero]
  let D := C * (X⁻¹).val
  have hD : IsUnit D := hC.mul (X⁻¹).isUnit
  refine ⟨φ.comp ι, q, φ.mapMatrix D, hq, hD.map _, ?_⟩
  intro w hw
  let Y := ((B.fibre.r (B.fibre.X (q ⟨w.val, hw⟩)⁻¹)).map ι)ᵀ
  have hY : C * V.ρ w = Y * C := by
    rw [he w hw]
    exact h ⟨w.val, hw⟩
  have hDX : D * X.val = C := by
    unfold D
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hDU : D * σ.symm.toRingHom.mapMatrix (U.ρ w) = Y * D := by
    apply X.isUnit.mul_right_cancel
    change D * (U.map σ.symm.toRingHom).ρ w * X.val = _
    rw [mul_assoc, ← hXg, ← mul_assoc, hDX, hY, mul_assoc, hDX]
  have hc := congrArg (φ.mapMatrix) hDU
  rw [map_mul φ.mapMatrix D (σ.symm.toRingHom.mapMatrix (U.ρ w)), hφ, map_mul φ.mapMatrix Y D] at hc
  exact hc

/-- An unramified twist or untwist keeps the parameter block. -/
theorem parameter_of_same_inertia {U V : WeilDeligneRep₂ x.k x.P ℂ 2}
    (hm : B.ParameterBlock x U) (h : ∀ g : x.W, g.val ∈ Conductor.J x → V.ρ g = U.ρ g) :
    B.ParameterBlock x V := by
  obtain ⟨ι, q, C, hq, hC, ht⟩ := hm
  refine ⟨ι, q, C, hq, hC, fun w hw => ?_⟩
  rw [h w hw, ht w hw]

end NumberFieldES.GoodReduction.GeometricPlace

#print axioms NumberFieldES.Frobenius.align_prime
#print axioms NumberFieldES.Conductor.onto_inertiaMap
#print axioms NumberFieldES.GoodReduction.GeometricPlace.aligned_block
#print axioms NumberFieldES.GoodReduction.GeometricPlace.dual_matrices
#print axioms NumberFieldES.GoodReduction.GeometricPlace.matrix_power
#print axioms NumberFieldES.GoodReduction.GeometricPlace.parameter_of_attached
#print axioms NumberFieldES.GoodReduction.GeometricPlace.parameter_of_same_inertia