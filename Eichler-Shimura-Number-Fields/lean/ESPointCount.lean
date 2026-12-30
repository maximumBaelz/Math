import ArbitraryES

/-!
# Taylor's norm square at a spherical place

The Euler factor on the inertia-fixed space and the characteristic polynomial
on the full space agree at 1 when inertia acts trivially. The Hecke clause and
the rank-two weights give the two Satake coefficients. The product over
embeddings is then the rational norm with the Schur multiplicity.

The final counting step specifies the finite-field input explicitly. For a
good reduction B with local polynomial Q, its point set must satisfy
#B(k_v) = Q(1), and the point set of its m-th power must be identified with
m-tuples. The spherical Hecke eigenvalues must have the indicated normalization.
No point-count theorem for schemes is presumed in the algebraic deduction.
-/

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

/-- Evaluation at 1 makes the characteristic and inverse Euler conventions agree
when inertia fixes the entire space. -/
lemma full_fixed_eval {F : Type} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (W : Submodule F (Fin n → F))
    (hW : W = ⊤) (hM : ∀ y ∈ W, M.mulVecLin y ∈ W) :
    LinearMap.det (1 - (1 : F) • M.mulVecLin.restrict hM) = M.charpoly.eval 1 := by
  subst W
  let e : (⊤ : Submodule F (Fin n → F)) ≃ₗ[F] (Fin n → F) := Submodule.topEquiv
  have he : e.conj (M.mulVecLin.restrict hM) = M.mulVecLin := by
    ext x
    rfl
  rw [one_smul]
  conv_rhs =>
    rw [← Matrix.charpoly_mulVecLin, ← he, e.charpoly_conj,
      LinearMap.eval_charpoly, map_one]

lemma unramified_eval_one (ex : Exist k) {v : Place k} {n ℓ : ℕ} [Fact ℓ.Prime]
    {R : Gal(Qb/k) →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)}
    {Q Q' : (PadicAlgCl ℓ)[X]}
    (h : HasEulerFactor R v Q) (h' : Projector.HasPolynomial R v Q') :
    Q.eval 1 = Q'.eval 1 ∧ Q'.natDegree = n := by
  obtain ⟨p, g, hmax, hover, hf⟩ := ex.frobenius v
  obtain ⟨hI, hchar⟩ := h' p hmax hover
  obtain ⟨hM, he⟩ := h p hmax hover g hf
  have hW : FontaineMazurTheory.fixedVectors R (p.inertia Gal(Qb/k)) = ⊤ := by
    apply top_unique
    intro x _ t ht
    rw [hI t ht]
    exact Matrix.one_mulVec x
  rw [← hchar g hf, he, full_fixed_eval _ _ hW, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]
  exact ⟨rfl, rfl⟩

theorem prod_norm_one {E : Type} [Field E] [NumberField E] {d : ℕ}
    {Q : ℤ[X]} {R : E[X]}
    (h : Q.map (algebraMap ℤ ℂ) = ∏ᶠ ψ : E →+* ℂ, (R.map ψ) ^ d) :
    ((Q.eval 1 : ℤ) : ℚ) = (Algebra.norm ℚ (R.eval 1)) ^ d := by
  let _ : Fintype (E →+* ℂ) := Fintype.ofFinite _
  have hp := congrArg (Polynomial.eval (1 : ℂ)) h
  rw [Polynomial.eval_one_map, finprod_eq_prod_of_fintype, Polynomial.eval_prod] at hp
  simp only [Polynomial.eval_pow, Polynomial.eval_one_map, Finset.prod_pow] at hp
  apply (algebraMap ℚ ℂ).injective
  rw [map_intCast, map_pow, Algebra.norm_eq_prod_embeddings ℚ ℂ]
  have hprod : (∏ ψ : E →+* ℂ, ψ (R.eval 1)) = ∏ ψ : E →ₐ[ℚ] ℂ, ψ (R.eval 1) :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ) _ _ (fun _ => rfl)
  rw [← hprod]
  simpa using hp

theorem hecke_value (ex : Exist k) {P : Pair k ℂ} {π : CF k} {v : Place k}
    (hwt : Weights P π) (hr : π.rk = 2)
    (hE : EulerFactorsAt P π v) (hsph : (π.f.loc v).Sph)
    {R : P.E[X]} (hR : Realizes P v R) :
    ∃ H : P.E[X], H.map P.E.subtype = polynomial (satI {π}) 1 v ∧
      H.natDegree = 2 ∧ R.eval 1 = H.eval 1 := by
  obtain ⟨H, _, he, hh⟩ := hE.hecke hsph
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨d, hd⟩ := (ex.form P).2.1
  obtain ⟨⟨lam⟩, hpart⟩ := ex.part P d ℓ hd
  obtain ⟨n, t, ht⟩ := (hpart lam).2
  obtain ⟨c⟩ := ex.closure
  have hrank := (hwt ℓ lam c n d t ht).1.trans hr
  have hv := unramified_eval_one ex (hR ℓ lam c n d t ht away) (hh ℓ lam c n d t ht away)
  rw [Polynomial.eval_one_map, Polynomial.eval_one_map,
    Polynomial.natDegree_map, hrank] at hv
  exact ⟨H, he, hv.2, lam.injective hv.1⟩

/-- Recover both Hecke parameters in the coefficient field directly from the
rank-two characteristic polynomial in the spherical clause. -/
lemma rankTwoTerms {E : Subfield ℂ} {H : E[X]} {q : ℕ} (hq : 1 < q)
    {r : Multiset ℂ}
    (h : H.map E.subtype = (r.map fun z => X - C ((√(q : ℝ) : ℂ) ^ 1 * z)).prod)
    (hdeg : H.natDegree = 2) :
    ∃ a s : E, E.subtype a = (√(q : ℝ) : ℂ) * r.sum ∧ E.subtype s = r.prod ∧
      H.eval 1 = 1 - a + q * s := by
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
  refine ⟨a, s, ha, hs, E.subtype.injective ?_⟩
  rw [← eval_one_map, hpoly, map_add, map_sub, map_one, map_mul E.subtype, map_natCast, ha, hs]
  simp

/-- Extract the count of a product of copies when the point set of the base
factor is supplied, together with the usual finite-field Frobenius formula. -/
theorem productCount {A B : Type} {m d : ℕ} (hm : m * d = 2)
    (u : A ≃ (Fin m → B)) {Q : ℤ[X]} {N : ℚ}
    (hc : (Nat.card B : ℤ) = Q.eval 1)
    (hp : ((Q.eval 1 : ℤ) : ℚ) = N ^ d) : (Nat.card A : ℚ) = N ^ 2 := by
  have hp' : (Nat.card B : ℚ) = N ^ d := by
    rw [← hc] at hp
    simpa using hp
  rw [Nat.card_congr u, Nat.card_fun, Nat.card_fin, Nat.cast_pow, hp', ← pow_mul, mul_comm d, hm]

/-- A statement tied to the complex Satake parameters by the given embedding
of the actual coefficient field. -/
def TaylorFactor (P : Pair k ℂ) (π : CF k) (d : ℕ) (Q : ℤ[X]) (v : Place k) : Prop :=
  ∃ a s : P.E, P.E.subtype a = (√(v.asIdeal.absNorm : ℝ) : ℂ) * (satI {π} v).sum ∧
    P.E.subtype s = (satI {π} v).prod ∧
    let N := Algebra.norm ℚ (1 - a + v.asIdeal.absNorm * s)
    ((Q.eval 1 : ℤ) : ℚ) = N ^ d ∧
    ∀ m : ℕ, m * d = 2 →
      (((Q.eval 1 : ℤ) : ℚ) ^ m = N ^ 2 ∧
        ∀ A B : Type, (A ≃ (Fin m → B)) → (Nat.card B : ℤ) = Q.eval 1 →
          (Nat.card A : ℚ) = N ^ 2)

theorem taylorLocal (ex : Exist k) {P : Pair k ℂ} {π : CF k} {v : Place k}
    (hwt : Weights P π) (hr : π.rk = 2)
    (hE : EulerFactorsAt P π v) (hsph : (π.f.loc v).Sph)
    {R : P.E[X]} (hR : Realizes P v R)
    {d : ℕ} {Q : ℤ[X]}
    (h : Q.map (algebraMap ℤ ℂ) = ∏ᶠ ψ : P.E →+* ℂ, (R.map ψ) ^ d) :
    TaylorFactor P π d Q v := by
  let _ : NumberField P.E := (ex.form P).1
  obtain ⟨H, hh, hdeg, hev⟩ := hecke_value ex hwt hr hE hsph hR
  obtain ⟨a, s, ha, hs, hone⟩ := rankTwoTerms (r := satI {π} v)
    (NumberField.HeightOneSpectrum.one_lt_absNorm v) hh hdeg
  have hnorm := prod_norm_one h
  rw [hev, hone] at hnorm
  refine ⟨a, s, ha, hs, hnorm, ?_⟩
  intro m hm
  refine ⟨?_, fun _ _ u hc => productCount hm u hc hnorm⟩
  rw [hnorm, ← pow_mul, mul_comm d, hm]

/-- Taylor's local norm-square consequence of the same witnesses that occur
in Conclusion, retaining the local factor and index data. -/
theorem taylorFromConclusion {π : CF k} (ep : EveryPlace) (hr : π.rk = 2)
    (hc : Conclusion π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (Q : Place k → ℤ[X]),
      Belongs P π ∧ NumberField P.E ∧ TraceField π P.E ∧ P.Index d ∧
      (d = 1 ∨ d = 2) ∧
      topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ) ∧
      IsEulerProduct P.A Q ∧
      ∀ v, (π.f.loc v).Sph → TaylorFactor P π d (Q v) v := by
  obtain ⟨P, d, hp, _, he, htr, hd, _, hd12, _, hdim, _, heuler,
    _, _, Q, _, hQ, hlocal⟩ := hc
  have hwt := ((ep k).2.1 P π hp).2
  refine ⟨P, d, Q, hp, he, htr, hd, hd12, hdim, hQ, fun v hv => ?_⟩
  obtain ⟨_, _, hR, _, _, hprod, _⟩ := hlocal v
  exact taylorLocal (ep k).1 hwt hr (heuler v).1 hv hR hprod

/-- Apply the formula to prescribed spherical Hecke eigenvalues. The count of
the original factor is the external good-reduction point-count theorem.
The equivalence identifies points of the chosen power with tuples of points. -/
theorem TaylorFactor.pointCount {P : Pair k ℂ} {π : CF k} {v : Place k}
    {Q : ℤ[X]} {d : ℕ} (h : TaylorFactor P π d Q v) (hd : d = 1 ∨ d = 2)
    {a s : P.E} (ha : P.E.subtype a = (√(v.asIdeal.absNorm : ℝ) : ℂ) * (satI {π} v).sum)
    (hs : P.E.subtype s = (satI {π} v).prod)
    {A B : Type} (u : A ≃ (Fin (2 / d) → B))
    (hc : (Nat.card B : ℤ) = Q.eval 1) :
    (Nat.card A : ℚ) = (Algebra.norm ℚ (1 - a + v.asIdeal.absNorm * s)) ^ 2 := by
  obtain ⟨a', s', ha', hs', -, counts⟩ := h
  have hae := P.E.subtype.injective (ha.trans ha'.symm)
  have hse := P.E.subtype.injective (hs.trans hs'.symm)
  rw [hae, hse]
  have hm : 2 / d * d = 2 := by rcases hd with rfl | rfl <;> decide
  exact (counts _ hm).2 A B u hc

end NumberFieldES

