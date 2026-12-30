import ESExact
import ESConductorSupport

/-! The full reciprocal Euler polynomial at every spherical place. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open NumberField Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open scoped Classical

namespace NumberFieldES
variable {k : Fld} [NumberField k]

lemma fixed_reciprocal {F : Type} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (W : Submodule F (Fin n → F))
    (z : F) (hz : z ≠ 0) (hW : W = ⊤) (hM : ∀ y ∈ W, M.mulVecLin y ∈ W) :
    LinearMap.det (1 - z • M.mulVecLin.restrict hM) = z ^ n * M.charpoly.eval z⁻¹ := by
  subst W
  let e : (⊤ : Submodule F (Fin n → F)) ≃ₗ[F] (Fin n → F) := Submodule.topEquiv
  have he : e.conj (M.mulVecLin.restrict hM) = M.mulVecLin := by
    ext x
    rfl
  have hd : Module.finrank F ↥(⊤ : Submodule F (Fin n → F)) = n := by
    simp
  conv_rhs =>
    rw [← Matrix.charpoly_mulVecLin, ← he, e.charpoly_conj, LinearMap.eval_charpoly]
  have ht := LinearMap.det_smul z (algebraMap F (Module.End F ↥(⊤ : Submodule F (Fin n → F))) z⁻¹ -
    M.mulVecLin.restrict hM)
  rw [hd] at ht
  rw [← ht]
  congr 1
  ext y
  simp [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, hz]

lemma unramified_reciprocal (ex : Exist k) {v : Place k} {n ℓ : ℕ} [Fact ℓ.Prime]
    {R : Gal(Qb/k) →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)}
    {Q Q' : (PadicAlgCl ℓ)[X]}
    (h : HasEulerFactor R v Q) (h' : Projector.HasPolynomial R v Q') :
    (∀ z : PadicAlgCl ℓ, z ≠ 0 → Q.eval z = z ^ n * Q'.eval z⁻¹) ∧ Q'.natDegree = n := by
  obtain ⟨p, g, hmax, hover, hf⟩ := ex.frobenius v
  obtain ⟨hI, hchar⟩ := h' p hmax hover
  obtain ⟨hM, he⟩ := h p hmax hover g hf
  have hW : FontaineMazurTheory.fixedVectors R (p.inertia Gal(Qb/k)) = ⊤ := by
    apply top_unique
    intro x _ t ht
    rw [hI t ht]
    exact Matrix.one_mulVec x
  rw [← hchar g hf, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨fun z hz => ?_,rfl⟩
  rw [he, fixed_reciprocal _ _ z hz hW]

theorem hecke_reciprocal (ex : Exist k) {P : Pair k ℂ} {π : CF k} {v : Place k}
    (hwt : Weights P π) (hr : π.rk = 2)
    (hE : EulerFactorsAt P π v) (hsph : (π.f.loc v).Sph)
    {R : P.E[X]} (hR : Realizes P v R) :
    ∃ H : P.E[X], H.map P.E.subtype = polynomial (satI {π}) 1 v ∧
      H.natDegree = 2 ∧ ∀ z : P.E, z ≠ 0 → R.eval z = z ^ 2 * H.eval z⁻¹ := by
  obtain ⟨H, _, he, hh⟩ := hE.hecke hsph
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨d, hd⟩ := (ex.form P).2.1
  obtain ⟨⟨lam⟩, hpart⟩ := ex.part P d ℓ hd
  obtain ⟨n, t, ht⟩ := (hpart lam).2
  obtain ⟨c⟩ := ex.closure
  have hrank := (hwt ℓ lam c n d t ht).1.trans hr
  have hv := unramified_reciprocal ex (hR ℓ lam c n d t ht away) (hh ℓ lam c n d t ht away)
  rw [Polynomial.natDegree_map, hrank] at hv
  refine ⟨H,he,hv.2,fun z hz => lam.injective ?_⟩
  have ht' := hv.1 (lam z) ((map_ne_zero_iff lam lam.injective).mpr hz)
  rw [← map_inv₀, eval_map, eval₂_at_apply, eval_map, eval₂_at_apply] at ht'
  rw [map_mul,map_pow,ht']

lemma rankTwoPolynomial {E : Subfield ℂ} {H : E[X]} {q : ℕ} (hq : 1 < q)
    {r : Multiset ℂ}
    (h : H.map E.subtype = (r.map fun z => X - C ((√(q : ℝ) : ℂ) ^ 1 * z)).prod)
    (hdeg : H.natDegree = 2) :
    ∃ a s : E, E.subtype a = (√(q : ℝ) : ℂ) * r.sum ∧ E.subtype s = r.prod ∧
      H = X^2 - C a * X + C (q * s) := by
  have hc : r.card = 2 := by
    have hh := natDegree_multiset_prod_X_sub_C_eq_card
      (r.map fun z => (√(q : ℝ) : ℂ) ^ 1 * z)
    rw [Multiset.map_map, Multiset.card_map] at hh
    have hnat : (H.map E.subtype).natDegree = r.card := by rw [h]; exact hh
    rwa [natDegree_map, hdeg, eq_comm] at hnat
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp hc
  change r = x ::ₘ ({y} : Multiset ℂ) at hxy
  have hsqrt : (√(q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  have hpoly : H.map E.subtype = X^2 - C ((√(q : ℝ) : ℂ) * r.sum) * X +
      C ((q : ℂ) * r.prod) := by
    rw [h, hxy, ← hsqrt]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      pow_one, map_mul, map_pow, map_add]
    ring
  let a : E := -H.coeff 1
  let s : E := H.coeff 0 / q
  have ha : E.subtype a = (√(q : ℝ) : ℂ) * r.sum := by
    unfold a
    rw [map_neg, ← coeff_map, hpoly]
    simp [coeff_X_pow, coeff_C]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : E.subtype s = r.prod := by
    unfold s
    rw [map_div₀, ← coeff_map, hpoly, map_natCast, div_eq_iff hq0]
    simp [coeff_X_pow, coeff_C, mul_comm]
  refine ⟨a,s,ha,hs,Polynomial.map_injective E.subtype E.subtype.injective ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, map_mul, map_natCast, Polynomial.map_natCast, ha, hs, hpoly]

theorem full_spherical {π : CF k} {P : Pair k ℂ} {v : Place k} {R : P.E[X]}
    (hp : ParallelTwo π) (hP : Belongs P π) (hsph : (π.f.loc v).Sph) (hR : Realizes P v R) :
    ∃ a s : P.E, P.E.subtype a = (√(v.asIdeal.absNorm : ℝ) : ℂ) * (satI {π} v).sum ∧
      P.E.subtype s = (satI {π} v).prod ∧ R = 1 - C a * X + C (v.asIdeal.absNorm * s) * X^2 := by
  obtain ⟨ex,loc,_⟩ := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k
  obtain ⟨hv, hwt⟩ := loc P π hP
  obtain ⟨H,he,hd,rev⟩ := hecke_reciprocal ex hwt hp.1 (hv v).1 hsph hR
  obtain ⟨a,s,ha,hs,eq⟩ := rankTwoPolynomial (r := satI {π} v)
    (NumberField.HeightOneSpectrum.one_lt_absNorm v) he hd
  refine ⟨a,s,ha,hs,?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_finite_compl
  apply (Set.finite_singleton (0 : P.E)).subset
  intro x hx
  by_contra hx'
  have hx0 : x ≠ 0 := hx'
  apply hx
  simp only [Set.mem_ofPred_eq]
  rw [rev x hx0,eq]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_one, eval_X]
  field_simp

end NumberFieldES
#print axioms NumberFieldES.fixed_reciprocal
#print axioms NumberFieldES.hecke_reciprocal
#print axioms NumberFieldES.full_spherical