import ArbitraryES

/-!
# Exact finite conductor ideals

The only direct appeal to a gln theorem is the automorphic dictionary
projection of `Results.words` in `exact_from_gln`. All remaining results
work uniformly with the corresponding local data.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open CharactersWithLocalConditions (Fld)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (FormExponent)
open MainClauses.AbelianCuspForms (Place)
open AutomorphicTensorProduct (CF)
open MainClauses.ArithmeticGeometry (IsConductor)
open scoped Classical

namespace NumberFieldES.Conductor

variable {k : Fld} [NumberField k] {π : CF k} {I : Ideal (𝓞 k)}

/-- Multiplicity of a prime ideal in the exact finite conductor. -/
def orderAt (I : Ideal (𝓞 k)) (v : Place k) : ℕ :=
  (normalizedFactors I).count v.asIdeal

/-- This ideal records the exponents of the form itself. It does not
include the discriminant term used for the completed L-function. -/
def ExactIdeal (π : CF k) (I : Ideal (𝓞 k)) : Prop :=
  I ≠ 0 ∧ ∀ v, FormExponent π v (orderAt I v)

theorem factor (hI : I ≠ 0) : ∏ᶠ v : Place k, v.asIdeal ^ orderAt I v = I := by
  refine Eq.trans ?_ (Ideal.finprod_heightOneSpectrum_factorization hI)
  apply finprod_congr
  intro v
  rw [HeightOneSpectrum.maxPowDividing,
      Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot]
  rfl

theorem exact_unique {J : Ideal (𝓞 k)} (hI : ExactIdeal π I)
    (hJ : ExactIdeal π J) : I = J := by
  have h : orderAt I = orderAt J :=
    funext fun v => NumberFieldES.exponent_unique (hI.2 v) (hJ.2 v)
  exact (factor hI.1).symm.trans ((congrArg (fun f : Place k → ℕ =>
    ∏ᶠ v : Place k, v.asIdeal ^ f v) h).trans (factor hJ.1))

private theorem order_product (a : Place k → ℕ) (s : Finset (Place k)) (v : Place k) :
    orderAt (∏ w ∈ s, w.asIdeal ^ a w) v = if v ∈ s then a v else 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, orderAt, normalizedFactors_one, Multiset.count_zero, Finset.notMem_empty, ite_false]
  | @insert w s hw ih =>
    have hn : ∏ t ∈ s, t.asIdeal ^ a t ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ t.ne_bot
    rw [Finset.prod_insert hw]
    unfold orderAt at ih ⊢
    rw [normalizedFactors_mul (pow_ne_zero _ w.ne_bot) hn, Multiset.count_add,
      normalizedFactors_of_irreducible_pow (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible,
      normalize_eq, Multiset.count_replicate, ih]
    by_cases he : v = w
    · subst v
      simp [hw]
    · have hne : v.asIdeal ≠ w.asIdeal := fun h => he (HeightOneSpectrum.ext h)
      simp [he, hne.symm]

theorem exact_of_support {a : Place k → ℕ} (hs : (Function.support a).Finite)
    (ha : ∀ v, FormExponent π v (a v)) :
    ExactIdeal π (∏ v ∈ hs.toFinset, v.asIdeal ^ a v) := by
  refine ⟨Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ t.ne_bot, ?_⟩
  intro v
  rw [order_product]
  have e : (if v ∈ hs.toFinset then a v else 0) = a v := by
    simp [Set.Finite.mem_toFinset, Function.mem_support]
    exact Eq.symm
  rw [e]
  exact ha _

/-- Strip the one-element isobaric sum from a local conductor clause. -/
private theorem form_exp_from_singleton (v : Place k) (a : ℕ)
    (hl : let x := WeilDeligneTheory.ptV k v
          let U := WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ
            (AutomorphicTensorProduct.rank {π})
          (∃ V : U, V.IsFrobeniusSemisimple ∧ V.par = LocalLanglandsTheory.finiteParameter x {π}) ∧
          ∀ V : U, V.par = LocalLanglandsTheory.finiteParameter x {π} →
            MainClauses.ArithmeticGeometry.IsArtinExponent (x := x) V a) :
    FormExponent π v a := by
  have hr : AutomorphicTensorProduct.rank {π} = π.rk := by
    simp [AutomorphicTensorProduct.rank]
  have hp : LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) {π} =
      π.f.par (WeilDeligneTheory.ptV k v) := by
    unfold LocalLanglandsTheory.finiteParameter
    exact Multiset.singleton_bind _ _
  rw [hr] at hl
  obtain ⟨⟨V, hV, hpar⟩, hrest⟩ := hl
  exact ⟨⟨V, hV, hpar.trans hp⟩, fun W hW => hrest W (hW.2.trans hp.symm)⟩

theorem finite_exponents (h : ∃ C, IsConductor ({π} : AutomorphicTensorProduct.Isob k) C) :
    ∃ a : Place k → ℕ, (Function.support a).Finite ∧ ∀ v, FormExponent π v (a v) := by
  obtain ⟨_, a, ha, hloc, _⟩ := h
  refine ⟨a, ha, ?_⟩
  intro v
  have hv := hloc v
  exact form_exp_from_singleton v (a v) ⟨hv.1, fun W hW => (hv.2 W hW).1⟩

theorem exact_exists_unique (h : ∃ C, IsConductor ({π} : AutomorphicTensorProduct.Isob k) C) :
    ∃! I, ExactIdeal π I := by
  obtain ⟨a, hs, ha⟩ := finite_exponents h
  have hi := exact_of_support hs ha
  exact ⟨_, hi, fun _ hj => exact_unique hj hi⟩

theorem exact_from_dictionary (D : MainClauses.ArithmeticGeometry.Dict.OverField k)
    (π : CF k) (hu : π.f.Unitary) : ∃! I, ExactIdeal π I := by
  have ht : AutomorphicTensorProduct.Unit {π} := by
    intro σ hσ
    rw [Multiset.mem_singleton.mp hσ]
    exact hu
  obtain ⟨P,hP,_⟩ := D.bijection.2 {π} ht
  exact exact_exists_unique ⟨P.level, (D.isobaric P _ hP).level⟩

theorem exact_from_gln (π : CF k) (hu : π.f.Unitary) : ∃! I, ExactIdeal π I :=
  exact_from_dictionary (Results.words.2.2.2.2.2.2.2.2.1.2 k) π hu

theorem ExactIdeal.order_eq_conductor
    (hI : ExactIdeal π I) {P : GeneralLinearForms.MainStatements₂.Isobaric k}
    (hs : MainClauses.ArithmeticGeometry.Dict.SameLocalInvariants P {π}) (v : Place k) :
    orderAt I v = P.conductor v := by
  apply NumberFieldES.exponent_unique (hI.2 v)
  exact form_exp_from_singleton _ _ (hs.conductor v)

theorem order_pow (I : Ideal (𝓞 k)) (m : ℕ) (v : Place k) :
    orderAt (I ^ m) v = m * orderAt I v := by
  rw [orderAt, orderAt, normalizedFactors_pow, Multiset.count_nsmul]

theorem square_iff_even (hI : I ≠ 0) : IsSquare I ↔ ∀ v : Place k, Even (orderAt I v) := by
  constructor
  · intro h v
    obtain ⟨J, rfl⟩ := (isSquare_iff_exists_sq _).mp h
    rw [order_pow]
    exact even_two.mul_right _
  · intro he
    let S := normalizedFactors I
    refine ⟨∏ p ∈ S.toFinset, p ^ (S.count p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    have hprod : S.prod = I := Ideal.prod_normalizedFactors_eq_self hI
    rw [Finset.prod_multiset_count] at hprod
    apply hprod.symm.trans
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp' : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    have e : Even (S.count p) := he ⟨p, Ideal.isPrime_of_prime hp', hp'.ne_zero⟩
    rw [← pow_add]
    obtain ⟨n,hn⟩ := e
    congr 1
    omega

theorem ExactIdeal.square_of_even (hI : ExactIdeal π I)
    (he : ∀ v a, FormExponent π v a → Even a) : IsSquare I :=
  (square_iff_even hI.1).mpr (fun v => he v _ (hI.2 v))

theorem ExactIdeal.odd_of_nonsquare (hI : ExactIdeal π I) (hne : ¬IsSquare I) :
    ∃ v a, FormExponent π v a ∧ Odd a := by
  by_contra h
  apply hne
  apply hI.square_of_even
  intro v a ha
  by_contra he
  exact h ⟨v,a,ha,Nat.not_even_iff_odd.mp he⟩

open MainClauses.AbelianCuspForms (AbelianVariety Pair)
open AbelianMotives.ClassicalResults₂.WeightOneSystems
  (VarietyExponent LocalGlobalCompatibilityAt)

/-- The whole variety, with the conductor defined on its entire Tate module. -/
def VarietyIdeal (A : AbelianVariety k) (J : Ideal (𝓞 k)) : Prop :=
  J ≠ 0 ∧ ∀ v, VarietyExponent A v (orderAt J v)

theorem ExactIdeal.variety_power (hI : ExactIdeal π I) {P : Pair k ℂ}
    {d : ℕ} (hd : P.Index d) (hloc : ∀ v, LocalGlobalCompatibilityAt P π v) :
    VarietyIdeal P.A (I ^ (d * Module.finrank ℚ P.E)) := by
  refine ⟨pow_ne_zero _ hI.1, ?_⟩
  intro v
  obtain ⟨a, ha, hv⟩ := (hloc v).conductor d hd
  rw [order_pow, NumberFieldES.exponent_unique (hI.2 v) ha]
  exact hv

open AbelianMotives.ClassicalResults₂.WeightOneSystems (Exist)

theorem variety_exp_unique (ex : Exist k) {A : AbelianVariety k} {v : Place k} {a b : ℕ}
    (ha : VarietyExponent A v a) (hb : VarietyExponent A v b) : a = b := by
  obtain ⟨ℓ, hℓ, _⟩ := NumberFieldES.prime_away v
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨n, ρ, hρ⟩ := ex.tate A ℓ
  obtain ⟨c⟩ := ex.closure
  obtain ⟨σ⟩ := ex.complex ℓ
  obtain ⟨V, hV⟩ := (ha ℓ c n ρ hρ).1
  have h := (ha ℓ c n ρ hρ).2 V hV σ
  have h' := (hb ℓ c n ρ hρ).2 V hV σ
  obtain ⟨N, hN⟩ := h.1
  have he : (a : ℂ) = (b : ℂ) := (h.2 N hN).trans (h'.2 N hN).symm
  exact_mod_cast he

theorem variety_unique (ex : Exist k) {A : AbelianVariety k}
    {J : Ideal (𝓞 k)} (hI : VarietyIdeal A I) (hJ : VarietyIdeal A J) : I = J := by
  have h : orderAt I = orderAt J :=
    funext fun v => variety_exp_unique ex (hI.2 v) (hJ.2 v)
  exact (factor hI.1).symm.trans ((congrArg (fun f : Place k → ℕ =>
    ∏ᶠ v : Place k, v.asIdeal ^ f v) h).trans (factor hJ.1))

theorem ExactIdeal.variety_eq_power (hI : ExactIdeal π I) (ex : Exist k) {P : Pair k ℂ}
    {d : ℕ} (hd : P.Index d) (hloc : ∀ v, LocalGlobalCompatibilityAt P π v)
    {J : Ideal (𝓞 k)} (hJ : VarietyIdeal P.A J) :
    J = I ^ (d * Module.finrank ℚ P.E) :=
  variety_unique ex hJ (hI.variety_power hd hloc)

/-- The conductor of the completed L-function contains the absolute
discriminant, whereas the finite conductor is an integral ideal. -/
theorem ExactIdeal.completed (hI : ExactIdeal π I) {C : ℝ}
    (h : IsConductor ({π} : AutomorphicTensorProduct.Isob k) C) :
    C = ((discr k).natAbs ^ π.rk * I.absNorm : ℕ) := by
  obtain ⟨a, ha, hloc, hc⟩ := h
  have hx : ∀ v, FormExponent π v (a v) :=
    fun v => form_exp_from_singleton v (a v)
      ⟨(hloc v).1, fun W hW => ((hloc v).2 W hW).1⟩
  have hs : Function.mulSupport (fun v : Place k => v.asIdeal.absNorm ^ a v) ⊆
      Function.support a := by
    intro v hv h0
    apply hv
    change v.asIdeal.absNorm ^ a v = 1
    rw [h0, pow_zero]
  rw [hc, finprod_eq_prod_of_mulSupport_subset_of_finite _ hs ha,
    exact_unique hI (exact_of_support ha hx), map_prod]
  simp only [map_pow, AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]

theorem ExactIdeal.completed_square (hI : ExactIdeal π I) (hp : π.rk = 2)
    (hs : IsSquare I) {C : ℝ}
    (h : IsConductor ({π} : AutomorphicTensorProduct.Isob k) C) :
    ∃ m : ℕ, C = ((m ^ 2 : ℕ) : ℝ) := by
  obtain ⟨J, rfl⟩ := (isSquare_iff_exists_sq _).mp hs
  exact ⟨(discr k).natAbs * J.absNorm, by rw [hI.completed h, hp, map_pow, mul_pow]⟩

end NumberFieldES.Conductor
