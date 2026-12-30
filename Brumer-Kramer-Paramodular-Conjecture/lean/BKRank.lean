import Challenge

/-!
# Rational rank four in the abelian correspondence

The field `K` is the bottom intermediate field of the fixed algebraic
closure of the rationals. It is canonically isomorphic to the rationals.
Parameter theorems use the stated correspondence, comparison of automorphic
models and compatibility at every place. The final applications project
these inputs from the pinned upstream theorem. The converse establishes rank, rationality and the upstream weight-one
predicate. It makes no separate multiplicity count at infinity.
No assertion about the
symplectic sign or transfer to the paramodular group is made here.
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
open scoped Classical ComplexConjugate

namespace BKRank

abbrev K : Fld := ⊥
local instance (priority := high) nFK : NumberField K := by
  exact @NumberField.mk K _ inferInstance
    (IntermediateField.botEquiv ℚ Qb).symm.toLinearEquiv.finiteDimensional

def rat : Subfield ℂ := (algebraMap ℚ ℂ).fieldRange

theorem finrankRat : Module.finrank ℚ rat = 1 := by
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨(algebraMap ℚ rat).injective, ?_⟩
  intro x
  obtain ⟨q, h⟩ := x.2
  exact ⟨q, Subtype.ext (by simpa using h)⟩

theorem real_bot : ∃ τ : K →+* ℂ, ComplexEmbedding.IsReal τ := by
  let τ := (algebraMap ℚ ℂ).comp (IntermediateField.botEquiv ℚ Qb).toRingEquiv.toRingHom
  refine ⟨τ, ?_⟩
  ext x
  simp [τ]

def Rational (π : CF K) : Prop :=
  ∀ᶠ v in cofinite, (√(RamanujanSelberg.q v) : ℂ) * (satI {π} v).sum ∈ rat

def TypeFour (π : CF K) : Prop :=
  π.rk = 4 ∧ π.f.Unitary ∧ ∀ τ, π.f.inf τ =
    ((1 / 2 : ℂ) ::ₘ (1 / 2 : ℂ) ::ₘ (-1 / 2 : ℂ) ::ₘ (-1 / 2 : ℂ) ::ₘ (0 : Multiset ℂ))

theorem weight_one {π : CF K} (hp : TypeFour π) : IsWeightOne π := by
  refine ⟨hp.2.1, ?_⟩
  intro τ z hz
  simpa [hp.2.2 τ, or_assoc] using hz

theorem trace_test (corresp : Correspondence K)
    {P : Pair K ℂ} {π : CF K} {w : WeightForm K} (hwπ : Same w π)
    (hm : Matches P w) : Rational π ↔ P.E = rat := by
  have h : Rational π ↔ P.E ≤ rat := by
    rw [← corresp.traces P w hm rat]
    apply Filter.eventually_congr
    filter_upwards [hwπ.2] with v hv
    rw [hv]
  have hr : (⊥ : Subfield ℂ) = rat := Subfield.bot_eq_of_charZero
  simpa only [← hr, le_bot_iff] using h

theorem embedding_unique (E : Subfield ℂ) (hE : Module.finrank ℚ E = 1)
    (ψ : E →+* ℂ) : ψ = E.subtype := by
  ext x
  obtain ⟨q,rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hE).2 x
  simp

/-- Rationality also forces unramified self-duality. This statement
does not assert the sign of the bilinear form. -/
theorem inverse_satake (corresp : Correspondence K) (forms : Forms)
    {P : Pair K ℂ} {π : CF K} (hp : Belongs P π) (hr : P.E = rat) :
    ∀ᶠ v in cofinite, satI {π} v = (satI {π} v).map (·⁻¹) := by
  obtain ⟨w, hw⟩ := ((forms K).2.1 π).mp hp.1
  have h := (((forms K).2.2 w π hw).2.2 P).mpr hp
  have hb : P.bar = P := by
    have hc : (fun e => conj (P.φ e)) = P.φ := by
      funext e
      have hm : P.φ e ∈ P.E := (P.toImageField e).property
      rw [hr] at hm
      obtain ⟨q,hq⟩ := hm
      rw [← hq]
      simp
    unfold Pair.bar
    congr 1
  have hb' : Matches P.bar w := hb.symm ▸ h
  filter_upwards [hw.2, corresp.dual P w w h hb'] with v hv he
  rw [hv]
  exact he

theorem forward (corresp : Correspondence K) (forms : Forms)
    (π : CF K) (hp : TypeFour π) (ht : Rational π) :
    ∃ (P : Pair K ℂ) (d : ℕ), Belongs P π ∧
      (∀ P', Belongs P' π → P.Isogenous P') ∧
      P.E = rat ∧ Module.finrank ℚ P.E = 1 ∧ P.Index d ∧
      P.A.EndRank (d ^ 2) ∧ (d = 1 ∨ d = 2) ∧
      topologicalKrullDim P.A.X.left = (2 * d : ℕ) ∧
      (∀ τ, P.LieDim τ (2 * d)) := by
  obtain ⟨w, hwπ⟩ := ((forms K).2.1 π).mp (weight_one hp)
  obtain ⟨hr, hinf, hm⟩ := (forms K).2.2 w π hwπ
  have hw4 : w.f.n = 4 := hr.symm.trans hp.1
  obtain ⟨e, he⟩ := corresp.bijection
  obtain ⟨q, hq⟩ := e.surjective (Quot.mk _ w)
  obtain ⟨P, rfl⟩ := Quot.exists_rep q
  have hmatch := (he P w).mp hq
  have heq := (trace_test corresp hwπ hmatch).mp ht
  have hE : Module.finrank ℚ P.E = 1 := by rw [heq, finrankRat]
  obtain ⟨d, hd⟩ := corresp.index P
  obtain ⟨_, g, hg, hsize⟩ := corresp.dimension P w d hmatch hd
  rw [hw4,hE,mul_one] at hsize
  obtain ⟨τ,hτ⟩ := real_bot
  have hdiv := (corresp.realPlace P w d τ hτ hmatch hd).1
  rw [hw4] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hdiv
  have hn : d ≠ 0 := by
    intro h
    simp [h] at hdiv
  refine ⟨P, d, (hm P).mp hmatch, ?_, heq, hE, hd, ?_, by omega, ?_, ?_⟩
  · intro P' h'
    have heq' := e.injective (hq.trans ((he P' w).mpr ((hm P').mpr h')).symm)
    let S : Setoid (Pair K ℂ) := ⟨Pair.Isogenous, corresp.equivalence⟩
    exact @Quotient.exact _ S P P' heq'
  · simpa only [Pair.Index, hE, mul_one] using hd
  · rw [hg, show g = 2 * d by omega]
  · intro u
    have h := corresp.hodge P w d u hmatch hd
    have hne : (-1 / 2 : ℂ) ≠ 1 / 2 := by norm_num
    rw [← hinf u, hp.2.2 u] at h
    rw [Multiset.count_cons_of_ne hne, Multiset.count_cons_of_ne hne,
      Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_zero, zero_add,
      show (1+1:ℕ)=2 by rfl, mul_comm d 2] at h
    exact h

/-- The exponent is unique even though the upstream definition is relational. -/
theorem exponent_unique {π : CF K} {v : Place K} {a b : ℕ}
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


/-- The d-th power identity includes the bad finite primes. -/
def LocalData (P : Pair K ℂ) (π : CF K) (d : ℕ) : Prop :=
  (∀ v, EulerFactorsAt P π v ∧ LocalGlobalCompatibilityAt P π v) ∧
  (∀ v, ∃! a, FormExponent π v a ∧ VarietyExponent P.A v (d * a)) ∧
  ∃ Q : Place K → ℤ[X], IsEulerProduct P.A Q ∧
    ∀ v, ∃ R : P.E[X], (∀ i, IsIntegral ℤ (R.coeff i)) ∧
      (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
        R.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
      (Q v).map (algebraMap ℤ ℂ) = (R.map P.E.subtype) ^ d ∧
      ∀ s : ℂ, aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v) =
        LocalLanglandsTheory.localLFactorInv {motivic π} v s ^ d

theorem at_all_places (ep : EveryPlace)
    {P : Pair K ℂ} {π : CF K} {d : ℕ}
    (hp : Belongs P π) (hE : Module.finrank ℚ P.E = 1) (hd : P.Index d) :
    LocalData P π d := by
  obtain ⟨_, localData, hwA, prod⟩ := ep K
  have hloc := (localData P π hp).1
  refine ⟨hloc, ?_, ?_⟩
  · intro v
    obtain ⟨a, ha, hv⟩ := (hloc v).2.conductor d hd
    rw [hE, mul_one] at hv
    exact ⟨a, ⟨ha, hv⟩, fun _ hb => exponent_unique hb.1 ha⟩
  · obtain ⟨_, Q, _, _, _, _, _, hQ, _⟩ := hwA P.A
    have hf (ψ : P.E →+* ℂ) : Belongs (conjugate P ψ) π := by
      rw [embedding_unique P.E hE ψ]
      exact hp
    refine ⟨Q, hQ, ?_⟩
    intro v
    obtain ⟨R, hi, hr, _⟩ := (hloc v).1.euler
    have hall (s : ℂ) : aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v) =
        LocalLanglandsTheory.localLFactorInv {motivic π} v s ^ d := by
      rw [prod P d (fun _ => π) Q hd hf hQ v s]
      exact finprod_eq_single _ P.E.subtype (fun ψ h => (h (embedding_unique P.E hE ψ)).elim)
    refine ⟨R, hi, hr, ?_, hall⟩
    apply poly_eval (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    intro s
    rw [Polynomial.eval_map, Polynomial.eval_pow, Polynomial.eval_map, ← hr]
    exact hall s

theorem reverse_rank (corresp : Correspondence K) (forms : Forms) (ep : EveryPlace)
    (P : Pair K ℂ) (d : ℕ) (hE : P.E = rat) (hd : P.Index d)
    (hdpos : 0 < d) (hg : topologicalKrullDim P.A.X.left = (2 * d : ℕ)) :
    ∃! π, Belongs P π ∧ π.rk = 4 ∧ Rational π ∧ IsWeightOne π ∧ LocalData P π d := by
  obtain ⟨π,hπ,hu⟩ := ((ep K).1.form P).2.2
  obtain ⟨w,hw⟩ := ((forms K).2.1 π).mp hπ.1
  obtain ⟨hr, _, hm⟩ := (forms K).2.2 w π hw
  have h := (hm P).mpr hπ
  obtain ⟨_, r, hdim, he⟩ := corresp.dimension P w d h hd
  have hrank : Module.finrank ℚ P.E = 1 := by rw [hE, finrankRat]
  rw [hrank, mul_one] at he
  have hr' : r = 2 * d := by exact_mod_cast hdim.symm.trans hg
  have hn : π.rk = 4 := by
    rw [hr]
    apply Nat.eq_of_mul_eq_mul_right hdpos
    rw [← he, hr']
    omega
  exact ⟨π, ⟨hπ,hn,(trace_test corresp hw h).mpr hE,hπ.1,at_all_places ep hπ hrank hd⟩,
    fun _ h' => hu _ h'.1⟩


def Conclusion (π : CF K) : Prop :=
  ∃ (P : Pair K ℂ) (d : ℕ), Belongs P π ∧
    (∀ P', Belongs P' π → P.Isogenous P') ∧
    P.E = rat ∧ Module.finrank ℚ P.E = 1 ∧ P.Index d ∧
    P.A.EndRank (d ^ 2) ∧ (d = 1 ∨ d = 2) ∧
    topologicalKrullDim P.A.X.left = (2 * d : ℕ) ∧
    (∀ τ, P.LieDim τ (2 * d)) ∧
    (∀ᶠ v in cofinite, satI {π} v = (satI {π} v).map (·⁻¹)) ∧ LocalData P π d

theorem rank_four (corresp : Correspondence K) (forms : Forms) (ep : EveryPlace)
    (π : CF K) (hp : TypeFour π) (ht : Rational π) : Conclusion π := by
  obtain ⟨P,d,hP,hu,he,hE,hd,hend,hc,hg,hl⟩ := forward corresp forms π hp ht
  exact ⟨P,d,hP,hu,he,hE,hd,hend,hc,hg,hl,inverse_satake corresp forms hP he,at_all_places ep hP hE hd⟩

theorem from_gln (π : CF K) (hp : TypeFour π) (ht : Rational π) :
    Conclusion π := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  exact rank_four (h.1.2 K) h.2.2.1 h.2.2.2.1 π hp ht

theorem reverse_from_gln (P : Pair K ℂ) (d : ℕ) (hE : P.E = rat) (hd : P.Index d)
    (hdpos : 0 < d) (hg : topologicalKrullDim P.A.X.left = (2 * d : ℕ)) :
    ∃! π, Belongs P π ∧ π.rk = 4 ∧ Rational π ∧ IsWeightOne π ∧ LocalData P π d := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  exact reverse_rank (h.1.2 K) h.2.2.1 h.2.2.2.1 P d hE hd hdpos hg

end BKRank

#print axioms BKRank.rank_four
#print axioms BKRank.reverse_rank
#print axioms BKRank.from_gln
#print axioms BKRank.reverse_from_gln
