import Challenge

/-!
Rank-two specialization over arbitrary number fields.
This file takes the three upstream clauses as arguments up to the final link.
Use the public Challenge module for a statement check and the pinned
Results.All module for the proof-library version.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

open NumberField Filter Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open scoped Classical

namespace NumberFieldES

variable {k : Fld} [NumberField k]

/-- Parallel weight two, in unitary automorphic normalization. -/
def ParallelTwo (π : CF k) : Prop :=
  π.rk = 2 ∧ π.f.Unitary ∧
    ∀ τ, π.f.inf τ = ((1 / 2 : ℂ) ::ₘ (-1 / 2 : ℂ) ::ₘ (0 : Multiset ℂ))

theorem weight_one {π : CF k} (hp : ParallelTwo π) : IsWeightOne π := by
  refine ⟨hp.2.1, ?_⟩
  intro τ z hz
  simpa [hp.2.2 τ] using hz

/-- The arithmetic trace field characterized by all cofinite sets. -/
def TraceField (π : CF k) (E : Subfield ℂ) : Prop :=
  ∀ L : Subfield ℂ, (∀ᶠ v in cofinite,
    (√(RamanujanSelberg.q v) : ℂ) * (satI {π} v).sum ∈ L) ↔ E ≤ L

omit [NumberField ↥k] in
theorem prime_away (v : Place k) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 k) ∉ v.asIdeal := by
  by_cases h : (2 : 𝓞 k) ∈ v.asIdeal
  · refine ⟨3, Nat.prime_three, ?_⟩
    intro h3
    apply v.isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).2
    have h' : (3 : 𝓞 k) - 2 ∈ v.asIdeal := v.asIdeal.sub_mem h3 h
    norm_num at h'
    exact h'
  · exact ⟨2, Nat.prime_two, by simpa⟩

/-- The defining determinant pins down a polynomial, since a Frobenius
lift exists and the coefficient field is infinite. -/
theorem euler_unique (ex : Exist k) {v : Place k} {n ℓ : ℕ} [Fact ℓ.Prime]
    {R : Gal(Qb/k) →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)}
    {Q Q' : (PadicAlgCl ℓ)[X]}
    (h : HasEulerFactor R v Q) (h' : HasEulerFactor R v Q') : Q = Q' := by
  obtain ⟨p, g, hmax, hover, hf⟩ := ex.frobenius v
  obtain ⟨_, det⟩ := h p hmax hover g hf
  obtain ⟨_, det'⟩ := h' p hmax hover g hf
  apply Polynomial.funext
  intro T
  exact (det T).trans (det' T).symm

omit [NumberField ↥k] in
/-- The changed centre map lands in the field of the conjugate pair. -/
theorem image_mem (P : Pair k ℂ) (ψ : P.E →+* ℂ) (x : P.E) :
    ψ x ∈ (conjugate P ψ).E := by
  let P' := conjugate P ψ
  have hsub : P.E ≤ (P'.E.comap ψ).map P.E.subtype := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨e, rfl⟩
    refine ⟨P.toImageField e, ?_, rfl⟩
    change ψ (P.toImageField e) ∈ P'.E
    exact Subfield.subset_closure ⟨e, rfl⟩
  obtain ⟨y, hy, he⟩ := hsub x.property
  have hyx : y = x := Subtype.ext he
  subst y
  exact hy

/-- A polynomial which works for every constituent of a pair. -/
def Realizes (P : Pair k ℂ) (v : Place k) (Q : P.E[X]) : Prop :=
  ForParts P fun ℓ _ _ lam R => (ℓ : 𝓞 k) ∉ v.asIdeal →
    HasEulerFactor R v (Q.map lam)

/-- Conjugate local polynomials at *every* finite place. The same constituent
is evaluated twice. This includes ramified places and places above 2. -/
theorem conjugate_local (ex : Exist k) (P : Pair k ℂ)
    (ψ : P.E →+* ℂ) (v : Place k) (Q : P.E[X])
    (Q' : (conjugate P ψ).E[X]) (hq : Realizes P v Q)
    (hq' : Realizes (conjugate P ψ) v Q') :
    Q.map ψ = Q'.map (conjugate P ψ).E.subtype := by
  let P' := conjugate P ψ
  let r : P.E →+* P'.E := ψ.codRestrict P'.E (image_mem P ψ)
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨d, hd⟩ := (ex.form P').2.1
  obtain ⟨⟨lam⟩, hpart⟩ := ex.part P' d ℓ hd
  obtain ⟨n, t, ht⟩ := (hpart lam).2
  obtain ⟨c⟩ := ex.closure
  have a := hq ℓ (lam.comp r) c n d t ht away
  have b := hq' ℓ lam c n d t ht away
  have eq : Q.map r = Q' := by
    apply Polynomial.map_injective lam lam.injective
    rw [Polynomial.map_map]
    exact euler_unique ex a b
  rw [← eq, Polynomial.map_map]
  rfl

/-- The comparison of the centre maps also identifies the ranks. -/
theorem conjugate_rank (ep : EveryPlace)
    (P : Pair k ℂ) {π π' : CF k} (ψ : P.E →+* ℂ)
    (h : Belongs P π) (h' : Belongs (conjugate P ψ) π') : π'.rk = π.rk := by
  let P' := conjugate P ψ
  let r : P.E →+* P'.E := ψ.codRestrict P'.E (image_mem P ψ)
  have ex := (ep k).1
  have localData := (ep k).2.1
  obtain ⟨d, hd⟩ := (ex.form P').2.1
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨lam⟩, hpart⟩ := ex.part P' d 2 hd
  obtain ⟨n, t, ht⟩ := (hpart lam).2
  obtain ⟨c⟩ := ex.closure
  have h₁ := ((localData P π h).2 2 (lam.comp r) c n d t ht).1
  have h₂ := ((localData P' π' h').2 2 lam c n d t ht).1
  exact h₂.symm.trans h₁

/-- The same inverse polynomial works for all embeddings at this place. -/
theorem all_embeddings (ep : EveryPlace)
    (P : Pair k ℂ) {π : CF k} (h : Belongs P π)
    (family : (P.E →+* ℂ) → CF k)
    (hf : ∀ ψ, Belongs (conjugate P ψ) (family ψ)) (v : Place k) :
    ∃ Q : P.E[X], (∀ i, IsIntegral ℤ (Q.coeff i)) ∧ Realizes P v Q ∧
      (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
        Q.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
      ∀ ψ (s : ℂ), LocalLanglandsTheory.localLFactorInv {motivic (family ψ)} v s =
        Q.eval₂ ψ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have localData := (ep k).2.1
  obtain ⟨Q, hi, hQ, ht⟩ := ((localData P π h).1 v).1.euler
  refine ⟨Q, hi, ht, hQ, ?_⟩
  intro ψ s
  obtain ⟨Q', _, hQ', ht'⟩ := ((localData _ _ (hf ψ)).1 v).1.euler
  have he := conjugate_local (ep k).1 P ψ v Q Q' ht ht'
  rw [hQ' s, ← Polynomial.eval_map, ← Polynomial.eval_map, he]

/-- The matching pair exists and is unique up to the specified isogeny. -/
theorem matched (corresp : Correspondence k) (forms : Forms)
    (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ), Belongs P π ∧
      (∀ P', Belongs P' π → P.Isogenous P') ∧
      TraceField π P.E ∧ P.Index d ∧ (d = 1 ∨ d = 2) ∧
      (∀ τ : k →+* ℂ, ComplexEmbedding.IsReal τ → d = 1) ∧
      topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ) ∧
      (∀ τ, P.LieDim τ d) := by
  obtain ⟨w, hwπ⟩ := ((forms k).2.1 π).mp (weight_one hp)
  obtain ⟨hr, hinf, hm⟩ := (forms k).2.2 w π hwπ
  have hw2 : w.f.n = 2 := hr.symm.trans hp.1
  obtain ⟨e, he⟩ := corresp.bijection
  obtain ⟨q, hq⟩ := e.surjective (Quot.mk _ w)
  obtain ⟨P, rfl⟩ := Quot.exists_rep q
  have hmatch := (he P w).mp hq
  obtain ⟨d, hd⟩ := corresp.index P
  obtain ⟨hdiv, g, hg, heq⟩ := corresp.dimension P w d hmatch hd
  rw [hw2] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  have hn : d ≠ 0 := by
    intro h
    simp [h] at hdiv
  refine ⟨P, d, (hm P).mp hmatch, ?_, ?_, hd, by omega, ?_, ?_, ?_⟩
  · intro P' h'
    have heq' := e.injective (hq.trans ((he P' w).mpr ((hm P').mpr h')).symm)
    let S : Setoid (Pair k ℂ) := ⟨Pair.Isogenous, corresp.equivalence⟩
    exact @Quotient.exact _ S P P' heq'
  · intro L
    rw [← corresp.traces P w hmatch L]
    apply Filter.eventually_congr
    filter_upwards [hwπ.2] with v hv
    rw [hv]
  · intro τ hτ
    have h2 := (corresp.realPlace P w d τ hτ hmatch hd).1
    rw [hw2] at h2
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · rw [hw2, Nat.mul_assoc] at heq
    have hg' : g = d * Module.finrank ℚ P.E := by omega
    rw [hg, hg']
  · intro τ
    have h := corresp.hodge P w d τ hmatch hd
    have hne : (1 / 2 : ℂ) ≠ -1 / 2 := by norm_num
    rw [← hinf τ, hp.2.2 τ] at h
    rw [Multiset.count_cons_of_ne (Ne.symm hne), Multiset.count_cons_self,
      Multiset.count_zero, zero_add, mul_one] at h
    exact h


/-- The exponent is unique even though the upstream definition is relational. -/
theorem exponent_unique {π : CF k} {v : Place k} {a b : ℕ}
    (ha : FormExponent π v a) (hb : FormExponent π v b) : a = b := by
  obtain ⟨u, hu⟩ := ha.1
  have h := ha.2 u hu
  obtain ⟨N, hN⟩ := h.1
  have he : (a : ℂ) = (b : ℂ) := (h.2 N hN).trans (((hb.2 u hu).2 N hN).symm)
  exact_mod_cast he

/-- Evaluation at q^(-s) suffices for a polynomial identity. -/
theorem poly_eval {q : ℕ} (hq : 1 < q) {p r : ℂ[X]}
    (h : ∀ s : ℂ, p.eval ((q : ℂ) ^ (-s)) = r.eval ((q : ℂ) ^ (-s))) :
    p = r := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hl : Complex.log (q : ℂ) ≠ 0 := by
    intro e
    have hq' := Complex.exp_log hn
    rw [e, Complex.exp_zero] at hq'
    exact (show (q : ℂ) ≠ 1 by exact_mod_cast (show q ≠ 1 by omega)) hq'.symm
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_finite_compl
  apply (Set.finite_singleton (0 : ℂ)).subset
  intro x hx
  by_contra h0
  have hx0 : x ≠ 0 := h0
  have h' := h (-(Complex.log x / Complex.log q))
  rw [neg_neg, Complex.cpow_def_of_ne_zero hn, mul_div_cancel₀ _ hl,
    Complex.exp_log hx0] at h'
  exact hx h'

/-- A field norm with the Schur multiplicity, as an equality in ℂ[X]. -/
theorem as_polynomials (E : Subfield ℂ) [NumberField E] (v : Place k) (d : ℕ)
    (Q : ℤ[X]) (R : E[X])
    (h : ∀ s : ℂ, aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) Q =
            ∏ᶠ ψ : E →+* ℂ, R.eval₂ ψ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ d) :
    Q.map (algebraMap ℤ ℂ) = ∏ᶠ ψ : E →+* ℂ, (R.map ψ) ^ d := by
  let _ : Fintype (E →+* ℂ) := Fintype.ofFinite _
  apply poly_eval (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  intro s
  rw [finprod_eq_prod_of_fintype, Polynomial.eval_prod, Polynomial.eval_map]
  have h' := h s
  rw [finprod_eq_prod_of_fintype, Polynomial.aeval_def] at h'
  simpa only [Polynomial.eval_pow, Polynomial.eval_map] using h'

/-- All output fields and local data are produced by the deduction. -/
def Conclusion (π : CF k) : Prop :=
  ∃ (P : Pair k ℂ) (d : ℕ), Belongs P π ∧
    (∀ P', Belongs P' π → P.Isogenous P') ∧
    NumberField P.E ∧ TraceField π P.E ∧ P.Index d ∧
    P.A.EndRank (d ^ 2 * Module.finrank ℚ P.E) ∧
    (d = 1 ∨ d = 2) ∧ (∀ τ : k →+* ℂ, ComplexEmbedding.IsReal τ → d = 1) ∧
    topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ) ∧
    (∀ τ, P.LieDim τ d) ∧
    (∀ v, EulerFactorsAt P π v ∧ LocalGlobalCompatibilityAt P π v) ∧
    (∀ v, ∃! a, FormExponent π v a ∧
      VarietyExponent P.A v (d * Module.finrank ℚ P.E * a)) ∧
    ∃ (family : (P.E →+* ℂ) → CF k) (Q : Place k → ℤ[X]),
      (∀ ψ, Belongs (conjugate P ψ) (family ψ) ∧ (family ψ).rk = 2) ∧
      IsEulerProduct P.A Q ∧
      ∀ v, ∃ R : P.E[X], (∀ i, IsIntegral ℤ (R.coeff i)) ∧ Realizes P v R ∧
        (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
          R.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
        (∀ ψ (s : ℂ), LocalLanglandsTheory.localLFactorInv {motivic (family ψ)} v s =
          R.eval₂ ψ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
        ((Q v).map (algebraMap ℤ ℂ) = ∏ᶠ ψ : P.E →+* ℂ, (R.map ψ) ^ d) ∧
        ∀ s : ℂ, aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v) =
          ∏ᶠ ψ : P.E →+* ℂ, R.eval₂ ψ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ d

theorem arbitrary_field (corresp : Correspondence k) (forms : Forms) (ep : EveryPlace)
    (π : CF k) (hp : ParallelTwo π) : Conclusion π := by
  obtain ⟨P, d, hP, huniq, hE, hd, cases, hreal, hdim, hlie⟩ :=
    matched corresp forms π hp
  obtain ⟨ex, localData, hwA, prod⟩ := ep k
  have hloc := (localData P π hP).1
  refine ⟨P, d, hP, huniq, (ex.form P).1, hE, hd, hd, cases, hreal, hdim, hlie,
    hloc, ?_, ?_⟩
  · intro v
    obtain ⟨a, ha, hv⟩ := (hloc v).2.conductor d hd
    exact ⟨a, ⟨ha, hv⟩, fun _ hb => exponent_unique hb.1 ha⟩
  · choose family hf using
      (fun ψ : P.E →+* ℂ => (ex.form (conjugate P ψ)).2.2.exists)
    obtain ⟨_, Q, _, _, _, _, _, hQ, _⟩ := hwA P.A
    refine ⟨family, Q, fun ψ =>
      ⟨hf ψ, (conjugate_rank ep P ψ hP (hf ψ)).trans hp.1⟩, hQ, ?_⟩
    intro v
    obtain ⟨R, hi, ht, hR, hc⟩ := all_embeddings ep P hP family hf v
    refine ⟨R, hi, ht, hR, hc, ?_⟩
    have hall (s : ℂ) : aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v) =
        ∏ᶠ ψ : P.E →+* ℂ, R.eval₂ ψ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ d := by
      rw [prod P d family Q hd hf hQ v s]
      apply finprod_congr
      intro ψ
      rw [hc ψ s]
    let _ : NumberField P.E := (ex.form P).1
    exact ⟨as_polynomials P.E v d (Q v) R hall, hall⟩

/-- This final step links to the actual upstream theorem name. -/
theorem from_gln (π : CF k) (hp : ParallelTwo π) : Conclusion π := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  exact arbitrary_field (h.1.2 k) h.2.2.1 h.2.2.2.1 π hp

end NumberFieldES

#print axioms NumberFieldES.arbitrary_field
#print axioms NumberFieldES.from_gln
