import QBlock02

/-! The exact cyclic norm input and its application to binary norm forms.
Source repository constantterm/gln, tree 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
LocalNorms.lean has blob 7ff0f1ab4e7409e2f0756e8ea315191ff08a59f5.
Norm.lean has blob 7ea32c6e69ac5879419bd41a0ff0d63dd4cde500.
Upstream module AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HasseNormTheorem
(blob 04a849006bb899b7a501eeab5ba7d664157cd16b) proves
GeneralLinearForms.TwistedTrace.Has.exists_norm'.  Its IsNormAt and IsNorm
are unfolded here, as those modules are absent from Challenge.
After importing the full upstream module the intended bridge is
```lean
theorem gln_norm : NumberFieldES.Hasse.CyclicNormLaw := by
  intro E K _ _ _ _ _ _ b _ h re
  exact GeneralLinearForms.TwistedTrace.Has.exists_norm' (F := E) (K := K) (b := b) h re
```
-/
set_option autoImplicit false
open Module Matrix NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace NumberFieldES.Hasse

def CyclicNormLaw : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
    [IsGalois E K] {b : E} [IsCyclic Gal(K/E)],
    (∀ v : HeightOneSpectrum (𝓞 E), ∃ t : v.adicCompletion E ⊗[E] K,
      Algebra.norm (v.adicCompletion E) t = algebraMap E (v.adicCompletion E) b) →
    (∀ φ : E →+* ℝ, ∃ x : ℝ, x ^ finrank E K = φ b) →
    ∃ x : K, Algebra.norm E x = b

section Norms

variable {E F : Type} [Field E] [Field F]

private lemma global_norm {a : E} (t : QuadraticAlgebra E a 0) :
    Algebra.norm E t = t.re^2 - a*t.im^2 := by
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis a 0), det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_apply_one]
  ring

private lemma local_norm [Algebra E F] (a : E) (x y : F) :
    ∃ t : F ⊗[E] QuadraticAlgebra E a 0, Algebra.norm F t = x^2 - algebraMap E F a*y^2 := by
  let ω : QuadraticAlgebra E a 0 := QuadraticAlgebra.omega
  let e := QuadraticAlgebra.basis a 0
  let g := Algebra.TensorProduct.basis F e
  have h (r : F) (q : QuadraticAlgebra E a 0) :
      Algebra.leftMulMatrix g (r ⊗ₜ[E] q) =
      r • (Algebra.leftMulMatrix e q).map (algebraMap E F) := by
    ext i j
    simp [Algebra.leftMulMatrix_eq_repr_mul, g]
  refine ⟨x ⊗ₜ[E] 1 + y ⊗ₜ[E] ω, ?_⟩
  rw [Algebra.norm_eq_matrix_det g, map_add, h, h, det_fin_two]
  simp [e, ω, Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_apply_one]
  ring

variable [NumberField E]

theorem positive_norm (law : CyclicNormLaw) {a b : E} (ha : ¬ IsSquare a)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 E), ∃ x y : v.adicCompletion E,
      x^2 - algebraMap E _ a*y^2 = algebraMap E _ b)
    (hre : ∀ φ : E →+* ℝ, 0 < φ b) :
    ∃ x y : E, x^2 - a*y^2 = b := by
  let : Fact (¬ IsSquare a) := ⟨ha⟩
  let K := QuadraticAlgebra E a 0
  let : NumberField K := NumberField.of_module_finite E K
  have h2 : finrank E K = 2 := QuadraticAlgebra.finrank_eq_two a 0
  let : Algebra.IsQuadraticExtension E K := ⟨h2⟩
  let : IsGalois E K := Algebra.IsQuadraticExtension.isGalois E K
  let : IsCyclic Gal(K/E) := isCyclic_of_prime_card (by
    rw [IsGalois.card_aut_eq_finrank, h2])
  have ht : ∃ x : K, Algebra.norm E x = b := by
    apply law (K := K)
    · intro v
      obtain ⟨x,y,hxy⟩ := hloc v
      rw [← hxy]
      exact local_norm a x y
    · intro φ
      exact ⟨Real.sqrt (φ b), by rw [h2, Real.sq_sqrt (hre φ).le]⟩
  obtain ⟨t,ht⟩ := ht
  exact ⟨t.re,t.im,(global_norm t).symm.trans ht⟩


open Filter Topology

/-- Multiply by a norm which corrects all real signs at once. -/
theorem sign_correction {a b : E} (hb : b ≠ 0) (hb1 : b ≠ 1)
    (h : ∀ φ : E →+* ℝ, φ b < 0 → 0 < φ a) :
    ∃ w : E, ∀ φ : E →+* ℝ, 0 < φ (b*(w^2-a)) := by
  let r := (1+b)/(1-b)
  suffices hev : ∀ᶠ k : ℕ in atTop, ∀ φ : E →+* ℝ, 0 < φ (b*((r^k)^2-a)) by
    obtain ⟨k,hk⟩ := hev.exists
    exact ⟨r^k,hk⟩
  apply eventually_all.mpr
  intro φ
  have hzero : φ b ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hb
  have hone : 1 - φ b ≠ 0 := sub_ne_zero.mpr
    (Ne.symm (fun h' => hb1 (φ.injective (h'.trans (map_one φ).symm))))
  have hr : φ r ^ 2 = (1+φ b)^2/(1-φ b)^2 := by simp [r, div_pow]
  rcases lt_or_gt_of_ne hzero with hn|hp
  · have hlt : φ r ^ 2 < 1 := by
      rw [hr, div_lt_iff₀ (sq_pos_of_ne_zero hone)]
      nlinarith
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (φ r)) hlt
    filter_upwards [ht.eventually (gt_mem_nhds (h φ hn))] with k hk
    rw [map_mul, map_sub, map_pow, map_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    exact mul_pos_of_neg_of_neg hn (sub_neg.mpr hk)
  · have hlt : 1 < φ r ^ 2 := by
      rw [hr, lt_div_iff₀ (sq_pos_of_ne_zero hone)]
      nlinarith
    have ht := tendsto_pow_atTop_atTop_of_one_lt hlt
    filter_upwards [ht.eventually (eventually_gt_atTop (φ a))] with k hk
    rw [map_mul, map_sub, map_pow, map_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    exact mul_pos hp (sub_pos.mpr hk)

/-- Apply the cyclic norm theorem without a total positivity restriction on b. -/
theorem binary_norm (law : CyclicNormLaw) {a b : E} (ha : ¬ IsSquare a)
    (hb : b ≠ 0)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 E), ∃ x y : v.adicCompletion E,
      x^2 - algebraMap E _ a*y^2 = algebraMap E _ b)
    (hre : ∀ φ : E →+* ℝ, φ b < 0 → 0 < φ a) :
    ∃ x y : E, x^2 - a*y^2 = b := by
  by_cases hb1 : b = 1
  · exact ⟨1,0,by simp [hb1]⟩
  obtain ⟨w,hw⟩ := sign_correction hb hb1 hre
  have hl : ∀ v : HeightOneSpectrum (𝓞 E), ∃ x y : v.adicCompletion E,
      x^2 - algebraMap E _ a*y^2 = algebraMap E _ (b*(w^2-a)) := by
    intro v
    let f := algebraMap E (v.adicCompletion E)
    obtain ⟨x,y,hxy⟩ := hloc v
    refine ⟨x*f w+f a*y,x+y*f w,?_⟩
    rw [map_mul,map_sub,map_pow,← hxy]
    unfold f
    ring
  obtain ⟨x,y,hxy⟩ := positive_norm law ha hl hw
  have hw0 : w^2-a ≠ 0 := sub_ne_zero.mpr fun hw' => ha ⟨w,by rw [← hw',sq]⟩
  refine ⟨(x*w-a*y)/(w^2-a),(y*w-x)/(w^2-a),?_⟩
  field_simp
  linear_combination (w^2-a)*hxy

end Norms

section Matrices

abbrev M (F : Type) := Matrix (Fin 2) (Fin 2) F

theorem eqn_of_matrix {F : Type} [Field F] [CharZero F] {a b : F} (ha : a ≠ 0)
    (X Y : M F) (hi : X * X = scalar _ a) (hj : Y * Y = scalar _ b)
    (hc : X * Y = -(Y * X)) :
    ∃ x y : F, x^2 - a*y^2 = b := by
  have h1 := congrArg (fun z : M F => z 0 0) hi
  have h2 := congrArg (fun z : M F => z 0 0) hj
  have h3 := congrArg (fun z : M F => z 0 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  by_cases hz : X 1 0 = 0
  · have hs : a = (X 0 0)^2 := by rw [hz] at h1; linear_combination -h1
    have hh : X 0 0 ≠ 0 := fun he => ha (by rw [hs, he]; ring)
    refine ⟨(b+1)/2, (1-b)/(2*X 0 0), ?_⟩
    rw [hs]
    field_simp
    ring
  · refine ⟨(Y 0 0*X 1 0-X 0 0*Y 1 0)/X 1 0, Y 1 0/X 1 0, ?_⟩
    field_simp
    linear_combination (X 1 0)^2*h2 + (Y 1 0)^2*h1 - (X 1 0*Y 1 0)*h3

variable {E F D : Type} [Field E] [Field F] [DivisionRing D] [Algebra E D]

theorem split_map [Algebra E F]
    (e : (F ⊗[E] D) ≃ₐ[F] M F) :
    ∃ ρ : D →+* M F, ∀ t : E, ρ (algebraMap E D t) = scalar _ (algebraMap E F t) := by
  let u : D →ₐ[E] F ⊗[E] D := Algebra.TensorProduct.includeRight
  refine ⟨e.toRingEquiv.toRingHom.comp u.toRingHom, fun t => ?_⟩
  change e (u (algebraMap E D t)) = _
  rw [u.commutes, IsScalarTower.algebraMap_apply E F (F ⊗[E] D), e.commutes]
  rfl

private theorem trace_zero_square {X : M F} (hx : X.trace = 0) :
    ∃ s : F, X * X = Matrix.scalar _ s := by
  simp [Matrix.trace, Fin.sum_univ_two] at hx
  have h : X 1 1 = -X 0 0 := by linear_combination hx
  refine ⟨X 0 0 * X 0 0 + X 0 1 * X 1 0, ?_⟩
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h] <;> ring

section Central
variable [Algebra.IsCentral E D]

private theorem square_central (ρ : D →+* M F) (x y : D) :
    ∃ a : E, algebraMap E D a = (x*y-y*x)*(x*y-y*x) := by
  have ht : (ρ (x*y-y*x)).trace = 0 := by
    rw [map_sub, map_mul, map_mul, trace_sub, trace_mul_comm, sub_self]
  obtain ⟨s,hs⟩ := trace_zero_square ht
  apply Algebra.mem_bot.mp
  apply Algebra.IsCentral.out
  apply Subalgebra.mem_center_iff.mpr
  intro z
  apply ρ.injective
  rw [map_mul, map_mul ρ (_ * _), map_mul, hs]
  exact (Algebra.commutes s (ρ z)).symm


theorem symbol_presentation [CharZero E] [CharZero F] (hd : finrank E D = 4) (ρ : D →+* M F) :
    ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (QuaternionAlgebra E a 0 b ≃ₐ[E] D) := by
  have hn : ∃ x y : D, x * y ≠ y * x := by
    by_contra! hc
    have hs : Function.Surjective (Algebra.ofId E D) := fun z =>
      Algebra.mem_bot.mp (Algebra.IsCentral.out (Subalgebra.mem_center_iff.mpr (fun w => hc w z)))
    have h := (AlgEquiv.ofBijective (Algebra.ofId E D)
      ⟨(algebraMap E D).injective,hs⟩).toLinearEquiv.finrank_eq
    rw [Module.finrank_self, hd] at h
    contradiction
  obtain ⟨x,y,hxy⟩ := hn
  let i := x*y-y*x
  have hi : i ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨a,ha⟩ := square_central (E:=E) ρ x y
  change algebraMap E D a = i*i at ha
  have hna : a ≠ 0 := fun h => (mul_ne_zero hi hi) (ha.symm.trans (by rw [h,map_zero]))
  have hz : ∃ z : D, i*z ≠ z*i := by
    by_contra! hz
    have hcomm : ∀ w : D, i*w = w*i := fun w => hz w
    have hcomm' : ∀ w : D, ρ i * ρ w = ρ w * ρ i := by
      intro w
      rw [← map_mul, ← map_mul, hcomm]
    have htr : (ρ i).trace = 0 := by
      unfold i
      rw [map_sub, map_mul, map_mul, trace_sub, trace_mul_comm, sub_self]
    have hit : (ρ i * ρ i).trace = 0 := by
      conv_lhs => arg 1; rhs; unfold i; rw [map_sub, map_mul, map_mul]
      rw [mul_sub, trace_sub, ← mul_assoc, hcomm', mul_assoc, trace_mul_comm,
          mul_assoc, sub_self]
    obtain ⟨s,hs⟩ := trace_zero_square htr
    rw [hs] at hit
    simp [Matrix.trace] at hit
    have hzero : i*i = 0 := ρ.injective (by rw [map_mul, hs, hit, map_zero, map_zero])
    exact mul_ne_zero hi hi hzero
  obtain ⟨z,hz⟩ := hz
  let j := i*z-z*i
  have hj : j ≠ 0 := sub_ne_zero.mpr hz
  obtain ⟨b,hb⟩ := square_central (E:=E) ρ i z
  change algebraMap E D b = j*j at hb
  have hnb : b ≠ 0 := fun h => (mul_ne_zero hj hj) (hb.symm.trans (by rw [h,map_zero]))
  have hc : j*i = -(i*j) := by
    unfold j
    rw [sub_mul _ _ i, mul_sub i (i*z) (z*i), mul_assoc z i i, ← mul_assoc i i z, ← ha, Algebra.commutes]
    noncomm_ring
  let Q : QuaternionAlgebra.Basis D a 0 b :=
    ⟨i,j,i*j,by rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, ha],
      by rw [← Algebra.algebraMap_eq_smul_one, hb],rfl,by rw [zero_smul, zero_sub,hc]⟩
  have hq := Block.faithful_quaternion Q hna hnb
  have he : finrank E (QuaternionAlgebra E a 0 b) = finrank E D := by
    rw [QuaternionAlgebra.finrank_eq_four, hd]
  let : FiniteDimensional E D := FiniteDimensional.of_finrank_pos (by omega)
  have hbi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (show Function.Injective Q.liftHom.toLinearMap from hq)
  exact ⟨a,b,hna,hnb,⟨AlgEquiv.ofBijective Q.liftHom ⟨hq,hbi⟩⟩⟩


end Central

section Symbols

variable {a b : E}

theorem aniso (e : QuaternionAlgebra E a 0 b ≃ₐ[E] D)
    (x y z : E) (h : x^2-a*y^2-b*z^2 = 0) : y = 0 ∧ z = 0 := by
  let u : QuaternionAlgebra E a 0 b := ⟨x,y,z,0⟩
  let v : QuaternionAlgebra E a 0 b := ⟨x,-y,-z,0⟩
  have huv : u*v = 0 := by
    ext <;> simp [u,v] <;> first | ring1 | linear_combination h
  have he : e u * e v = 0 := by rw [← map_mul, huv, map_zero]
  rcases mul_eq_zero.mp he with h1|h2
  · have hz := e.injective (h1.trans (map_zero e).symm)
    exact ⟨congrArg QuaternionAlgebra.imI hz, congrArg QuaternionAlgebra.imJ hz⟩
  · have hz := e.injective (h2.trans (map_zero e).symm)
    constructor
    · simpa [v] using congrArg QuaternionAlgebra.imI hz
    · simpa [v] using congrArg QuaternionAlgebra.imJ hz

theorem local_solution [CharZero F] [Algebra E F]
    (e : QuaternionAlgebra E a 0 b ≃ₐ[E] D) (ha : a ≠ 0)
    (g : (F ⊗[E] D) ≃ₐ[F] M F) :
    ∃ x y : F, x^2-algebraMap E F a*y^2 = algebraMap E F b := by
  obtain ⟨ρ,hρ⟩ := split_map g
  let i : QuaternionAlgebra E a 0 b := ⟨0,1,0,0⟩
  let j : QuaternionAlgebra E a 0 b := ⟨0,0,1,0⟩
  have hi : i*i = algebraMap E _ a := by ext <;> simp [i]
  have hj : j*j = algebraMap E _ b := by ext <;> simp [j]
  have hc : i*j = -(j*i) := by ext <;> simp [i,j]
  refine eqn_of_matrix ((map_ne_zero_iff _ (algebraMap E F).injective).mpr ha)
    (ρ (e i)) (ρ (e j)) ?_ ?_ ?_
  · rw [← map_mul, ← map_mul, hi, e.commutes, hρ]
  · rw [← map_mul, ← map_mul, hj, e.commutes, hρ]
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hc, map_neg, map_neg]


/-- If both parameters are negative at a real embedding then there is an
embedding of the division ring into Hamilton's quaternions. -/
theorem hamilton (e : QuaternionAlgebra E a 0 b ≃ₐ[E] D) (φ : E →+* ℝ)
    (ha : φ a < 0) (hb : φ b < 0) :
    ∃ r : D →+* Quaternion ℝ, Function.Injective r := by
  let : Algebra E ℝ := φ.toAlgebra
  let i : Quaternion ℝ := ⟨0,Real.sqrt (-φ a),0,0⟩
  let j : Quaternion ℝ := ⟨0,0,Real.sqrt (-φ b),0⟩
  have h (s : E) : algebraMap E (Quaternion ℝ) s = ⟨φ s,0,0,0⟩ := rfl
  have hi : i*i = a • (1 : Quaternion ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one, h]
    ext <;> simp [i, Real.mul_self_sqrt (neg_nonneg.mpr ha.le)]
  have hj : j*j = b • (1 : Quaternion ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one, h]
    ext <;> simp [j, Real.mul_self_sqrt (neg_nonneg.mpr hb.le)]
  have hc : j*i = -(i*j) := by
    ext <;> simp [i,j]
    ring
  let Q : QuaternionAlgebra.Basis (Quaternion ℝ) a 0 b :=
    ⟨i,j,i*j,by rw [zero_smul, add_zero, hi],hj,rfl,by rw [zero_smul, zero_sub,hc]⟩
  let r : D →+* Quaternion ℝ := Q.liftHom.toRingHom.comp e.symm.toRingEquiv.toRingHom
  exact ⟨r,r.injective⟩

end Symbols
end Matrices

/-- A central quaternion division ring without an embedding into Hamilton's
quaternions ramifies at some finite place. -/
theorem finite_ramification (law : CyclicNormLaw) {E D : Type}
    [Field E] [NumberField E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    (hd : finrank E D = 4)
    (hn : ¬ ∃ r : D →+* Quaternion ℝ, Function.Injective r) :
    ∃ v : HeightOneSpectrum (𝓞 E),
      ¬Nonempty ((v.adicCompletion E ⊗[E] D) ≃ₐ[v.adicCompletion E] M (v.adicCompletion E)) := by
  by_contra! hs
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (𝓞 E)
  let v₀ : HeightOneSpectrum (𝓞 E) :=
    (HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField E)).symm ⟨m,hm⟩
  have : CharZero (v₀.adicCompletion E) :=
    charZero_of_injective_algebraMap (algebraMap E (v₀.adicCompletion E)).injective
  obtain ⟨g₀⟩ := hs v₀
  obtain ⟨ρ,_⟩ := split_map g₀
  obtain ⟨a,b,ha,hb,⟨e⟩⟩ := symbol_presentation hd ρ
  have hns : ¬ IsSquare a := by
    rintro ⟨x,hx⟩
    exact one_ne_zero (aniso e x 1 0 (by rw [hx]; ring)).1
  have hloc : ∀ v : HeightOneSpectrum (𝓞 E), ∃ x y : v.adicCompletion E,
      x^2 - algebraMap E _ a*y^2 = algebraMap E _ b := by
    intro v
    have : CharZero (v.adicCompletion E) :=
      charZero_of_injective_algebraMap (algebraMap E (v.adicCompletion E)).injective
    obtain ⟨g⟩ := hs v
    exact local_solution e ha g
  have hre : ∀ φ : E →+* ℝ, φ b < 0 → 0 < φ a := by
    intro φ h
    exact lt_of_le_of_ne (le_of_not_gt (fun h' => hn (hamilton e φ h' h)))
      ((map_ne_zero_iff φ φ.injective).mpr ha).symm
  obtain ⟨x,y,hxy⟩ := binary_norm law hns hb hloc hre
  exact one_ne_zero (aniso e x y 1 (by rw [hxy]; ring)).2

end NumberFieldES.Hasse
