import ArbitraryES

/-!
At an unramified place the determinant of the rank-two constituent is the
norm times the product of the two unitary Satake parameters. For a trivial
central character this gives the cyclotomic character on a cofinite set of
Frobenius classes. The passage to the full Galois group uses only the
finite-level statement below and the existence of Frobenius lifts.

In the full gln proof tree the finite-level hypothesis is supplied by
ClassFieldTheory.exists_isFrobeniusAbove_of_eventually from
ForMathlib.NumberTheory.ClassFieldTheory.Chebotarev. The compact statement
module does not include this theorem. We leave it as an explicit input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open NumberField Filter Polynomial IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace ESDeter
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

-- Prefer Mathlib's canonical instances to duplicate instances exported by the upstream file.
attribute [-instance] IntermediateField.isScalarTower_of_isScalarTower
attribute [-instance] ArtinAllFields.EF.MC.TupleDescent.DescentTheorem₂.topRing
attribute [-instance] ArtinAllFields.EF.MC.TupleDescent.DescentTheorem₂.unifGroup

open scoped Pointwise
open ArtinSatoTate (FrobAt FrobeniusExistsAtEveryPlace)

def FrobAbove {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (v : Place K)
    (σ : Gal(L/K)) : Prop :=
  ∃ w : Place L, w.under (𝓞 K) = v ∧ IsArithFrobAt (𝓞 K) σ w.asIdeal

/-- The cofinite-set consequence of finite-level Chebotarev. -/
def FiniteChebotarev (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) {P : Place K → Prop}, (∀ᶠ v in cofinite, P v) →
    ∃ v : Place K, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ FrobAbove v σ ∧ P v

theorem frob_conj {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {v : Place K} {σ τ : Gal(L/K)} (hv : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal)
    (hσ : FrobAbove v σ) (hτ : FrobAbove v τ) : IsConj σ τ := by
  obtain ⟨w, hw, hs⟩ := hσ
  obtain ⟨u, hu, ht⟩ := hτ
  have hw' : w.asIdeal.under (𝓞 K) = v.asIdeal := congrArg HeightOneSpectrum.asIdeal hw
  have hu' : u.asIdeal.under (𝓞 K) = v.asIdeal := congrArg HeightOneSpectrum.asIdeal hu
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
    w.asIdeal u.asIdeal (hw'.trans hu'.symm)
  have hs' := hs.conj g
  rw [← hg] at hs'
  have := hv u.asIdeal u.isPrime ⟨hu'.symm⟩
  refine isConj_iff.mpr ⟨g, ?_⟩
  have he := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hs' ht u.asIdeal.primeCompl_le_nonZeroDivisors
  have hi : ∀ x : 𝓞 L, (g * σ * g⁻¹) (algebraMap (𝓞 L) L x) = τ (algebraMap (𝓞 L) L x) :=
    fun x => congrArg (algebraMap (𝓞 L) L) (DFunLike.congr_fun he x)
  ext z
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) z
  rw [map_div₀, map_div₀, hi x, hi y]

theorem frob_restrict (E : FiniteGaloisIntermediateField K (AlgebraicClosure K))
    [NumberField E] {v : Place K} (Φ : FrobAt (AlgebraicClosure K) v) :
    FrobAbove v (AlgEquiv.restrictNormalHom E (Φ.σ : GaloisGroup K)) := by
  have := Φ.prime
  have hov : (Φ.P.under (𝓞 E)).under (𝓞 K) = v.asIdeal :=
    (Ideal.under_under Φ.P).trans Φ.lies.over.symm
  have hne : Φ.P.under (𝓞 E) ≠ ⊥ := by
    intro e
    rw [e, Ideal.under_bot] at hov
    exact v.ne_bot hov.symm
  refine ⟨⟨Φ.P.under (𝓞 E), inferInstance, hne⟩, HeightOneSpectrum.ext hov, ?_⟩
  let τ : GaloisGroup K := Φ.σ
  intro x
  change algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K))
    ((τ.restrictNormal E) • x - x ^ Nat.card (𝓞 K ⧸ (Φ.P.under (𝓞 E)).under (𝓞 K))) ∈ Φ.P
  have he : algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) ((τ.restrictNormal E) • x) =
      τ • (algebraMap (𝓞 E) (𝓞 (AlgebraicClosure K)) x) := by
    apply RingOfIntegers.coe_injective
    exact AlgEquiv.restrictNormal_commutes τ E (x : E)
  rw [map_sub, map_pow, he, hov]
  exact Φ.frob _

theorem frobenius_dense (cheb : FiniteChebotarev K) (hf : FrobeniusExistsAtEveryPlace)
    {P : Place K → Prop} (hp : ∀ᶠ v in cofinite, P v) :
    Dense {g : GaloisGroup K | ∃ v, P v ∧ ∃ Φ : FrobAt (AlgebraicClosure K) v,
      IsConj (Φ.σ : GaloisGroup K) g} := by
  intro σ
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [← map_mul_left_nhds_one, mem_map] at hU
  obtain ⟨E, sub⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hU
  let : NumberField E := NumberField.of_module_finite K E
  let r : GaloisGroup K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  obtain ⟨v, hu, hs, hv⟩ := cheb E (r σ) hp
  obtain ⟨Φ⟩ := hf K (AlgebraicClosure K) v
  let τ : GaloisGroup K := Φ.σ
  obtain ⟨c, hc⟩ := isConj_iff.mp (frob_conj hu (frob_restrict E Φ) hs)
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) c
  refine ⟨g * τ * g⁻¹, ?_, v, hv, Φ, isConj_iff.mpr ⟨g, rfl⟩⟩
  have hr : r (σ⁻¹ * (g * τ * g⁻¹)) = 1 := by
    change r g = c at hg
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, hg]
    exact inv_mul_eq_one.mpr hc.symm
  have hm : σ⁻¹ * (g * τ * g⁻¹) ∈ E.fixingSubgroup := by
    rw [← E.1.restrictNormalHom_ker]
    exact hr
  simpa using (show σ * (σ⁻¹ * (g * τ * g⁻¹)) ∈ U from sub hm)


theorem cyclotomic_eval (P : Ideal (𝓞 (AlgebraicClosure K))) [P.IsPrime]
    (away : (ℓ : 𝓞 (AlgebraicClosure K)) ∉ P) (σ : GaloisGroup K)
    (m : ℕ) (hf : ∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ^ m ∈ P) :
    (cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).val = (m : ℤ_[ℓ]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_natCast]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (ℓ ^ n)
  let a : 𝓞 (AlgebraicClosure K) := ⟨ζ, hζ.isIntegral (NeZero.pos _)⟩
  have ha : IsPrimitiveRoot a (ℓ ^ n) :=
    IsPrimitiveRoot.of_map_of_injective (by exact hζ) RingOfIntegers.coe_injective
  have hz : NeZero ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure K) ⧸ P) := by
    constructor
    rw [Nat.cast_pow]
    apply pow_ne_zero
    rw [← map_natCast (Ideal.Quotient.mk P), Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact away
  have hb := (ha.isRoot_cyclotomic (NeZero.pos _)).map (f := Ideal.Quotient.mk P)
  rw [map_cyclotomic, isRoot_cyclotomic_iff] at hb
  have hs : σ • a = a ^ ((PadicInt.toZModPow n)
      (cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).val).val := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.pow_eq_one
  have hp := Ideal.Quotient.eq.mpr (hf a)
  rw [hs, map_pow, map_pow] at hp
  have hm := (hb.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.mp hp
  rw [← hb.eq_orderOf] at hm
  exact (ZMod.natCast_zmod_val _).symm.trans ((ZMod.natCast_eq_natCast_iff ..).mpr hm)

def cyclo (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime] : GaloisGroup K →* PadicAlgCl ℓ :=
  (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom.comp ((Units.coeHom _).comp
    ((cyclotomicCharacter (AlgebraicClosure K) ℓ).comp
      (MulSemiringAction.toRingAut (GaloisGroup K) (AlgebraicClosure K))))

omit [NumberField K] in
theorem continuous_cyclo : Continuous (cyclo K ℓ) := by
  have hc : Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val
  exact hc.comp (Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ K
    (AlgebraicClosure K)))

theorem away_cofinite : ∀ᶠ v : Place K in cofinite, (ℓ : 𝓞 K) ∉ v.asIdeal := by
  rw [Filter.eventually_cofinite]
  simpa only [not_not, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using
    (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 K)})
       (by rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact NeZero.ne _))

theorem coeff_norm {α : System K} {v : Place K}
    (hcard : (α v).card = 2) (hone : (α v).prod = 1) :
    (polynomial α 1 v).coeff 0 = (v.asIdeal.absNorm : ℂ) := by
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
  rw [hab] at hone
  simp at hone
  rw [Polynomial.coeff_zero_eq_eval_zero, polynomial, hab]
  simp
  have hs : (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ 2 = v.asIdeal.absNorm := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  linear_combination (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ 2 * hone + hs


theorem cyclo_at_frob {v : Place K} (away : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (Φ : FrobAt (AlgebraicClosure K) v) :
    cyclo K ℓ (Φ.σ : GaloisGroup K) = v.asIdeal.absNorm := by
  have := Φ.prime
  have := Φ.lies
  have h : (ℓ : 𝓞 (AlgebraicClosure K)) ∉ Φ.P := by
    rw [← map_natCast (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K))), ← Ideal.mem_of_liesOver Φ.P v.asIdeal]
    exact away
  change algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter (AlgebraicClosure K) ℓ
    (Φ.σ : GaloisGroup K).toRingEquiv).val = _
  rw [cyclotomic_eval Φ.P h _ _ Φ.frob, map_natCast]

theorem cyclo_at_inertia {v : Place K} (away : (ℓ : 𝓞 K) ∉ v.asIdeal)
    {P : Ideal (𝓞 (AlgebraicClosure K))} [P.IsPrime] [P.LiesOver v.asIdeal]
    (σ : GaloisGroup K) (hi : ∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) :
    cyclo K ℓ σ = 1 := by
  have h : (ℓ : 𝓞 (AlgebraicClosure K)) ∉ P := by
    rw [← map_natCast (algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K))), ← Ideal.mem_of_liesOver P v.asIdeal]
    exact away
  change algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
    (cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).val = _
  rw [cyclotomic_eval P h σ 1 (by simpa only [pow_one] using hi), Nat.cast_one, map_one]

/-- The compatibility field of the upstream correspondence, isolated so that
the analytic definitions of automorphic representations are not used here. -/
def Compatible (P : Pair K ℂ) : Prop :=
  ∃ Q : Place K → P.E[X], ∀ᶠ v in cofinite, ∀ (p : ℕ) [Fact p.Prime], (p : 𝓞 K) ∉ v.asIdeal →
    ∀ (ψ : P.E →+* PadicAlgCl p) (n d : ℕ) (t : Rep K p n),
      Constituent P.A (fun e => ψ (P.toImageField e)) d t → HasPolynomial t v ((Q v).map ψ)

theorem cofinite_det_frob
    {α : System K} (hcard : ∀ᶠ v in cofinite, (α v).card = 2)
    (hone : ∀ᶠ v in cofinite, (α v).prod = 1) {P : Pair K ℂ} (hm : MatchesSystem P α)
    (compatible : Compatible P)
    (ψ : P.E →+* PadicAlgCl ℓ) {d : ℕ} {t : Rep K ℓ 2}
    (ht : Constituent P.A (fun e => ψ (P.toImageField e)) d t) :
    ∀ᶠ v : Place K in cofinite, ∀ Φ : FrobAt (AlgebraicClosure K) v,
      (t (Φ.σ : GaloisGroup K)).val.det = cyclo K ℓ (Φ.σ : GaloisGroup K) := by
  obtain ⟨Q, hQ, hQ'⟩ := hm
  obtain ⟨n, d', t', hc, hg⟩ := hQ' ℓ ψ
  obtain ⟨R, hR⟩ := compatible
  filter_upwards [hcard, hone, hQ, hg, hR, away_cofinite (K := K) (ℓ := ℓ)]
    with v hv ho hp hq hr away
  intro Φ
  have eh : (R v).map ψ = (Q v).map ψ := by
    have e₁ := (hr ℓ away ψ n d' t' hc Φ.P Φ.prime Φ.lies Φ.σ).2 Φ.frob
    have e₂ := (hq Φ.P Φ.prime Φ.lies Φ.σ).2 Φ.frob
    exact e₁.symm.trans e₂
  have he : (Q v).coeff 0 = (v.asIdeal.absNorm : P.E) := by
    apply P.E.subtype.injective
    rw [← Polynomial.coeff_map, hp, map_natCast]
    exact coeff_norm hv ho
  have ec := (hr ℓ away ψ 2 d t ht Φ.P Φ.prime Φ.lies Φ.σ).2 Φ.frob
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ec, eh, Polynomial.coeff_map, he,
    map_natCast, cyclo_at_frob away]
  norm_num

theorem sat_card {k : Fld} [NumberField k] (forms : Forms)
    {π : CF k} (hp : NumberFieldES.ParallelTwo π) :
    ∀ᶠ v in cofinite, (satI {π} v).card = 2 := by
  obtain ⟨w, hwπ⟩ := ((forms k).2.1 π).mp (NumberFieldES.weight_one hp)
  obtain ⟨hr, -, -⟩ := (forms k).2.2 w π hwπ
  filter_upwards [hwπ.2, w.sat] with v he hv
  exact (congrArg Multiset.card he).trans (hv.1.trans (hr.symm.trans hp.1))

def detRep (t : Rep K ℓ 2) : GaloisGroup K →* PadicAlgCl ℓ :=
  Matrix.detMonoidHom.comp ((Units.coeHom _).comp t.toMonoidHom)

/-- Agreement of the two continuous scalar characters on a dense set. -/
theorem det_eq_cyclo_system (cheb : FiniteChebotarev K)
    (hf : FrobeniusExistsAtEveryPlace)
    {α : System K} (hcard : ∀ᶠ v in cofinite, (α v).card = 2)
    (hone : ∀ᶠ v in cofinite, (α v).prod = 1) {P : Pair K ℂ} (hm : MatchesSystem P α)
    (compatible : Compatible P)
    (ψ : P.E →+* PadicAlgCl ℓ) {d : ℕ} {t : Rep K ℓ 2}
    (ht : Constituent P.A (fun e => ψ (P.toImageField e)) d t) (σ : GaloisGroup K) :
    (t σ).val.det = cyclo K ℓ σ := by
  have hd : Continuous (detRep t) := (Units.continuous_val.comp t.continuous).matrix_det
  have dense := frobenius_dense cheb hf (cofinite_det_frob hcard hone hm compatible ψ ht)
  have closed := isClosed_eq hd (continuous_cyclo (K := K) (ℓ := ℓ))
  refine closure_minimal ?_ closed (dense σ)
  rintro g ⟨v, hv, Φ, hconj⟩
  change detRep t g = cyclo K ℓ g
  rw [← isConj_iff_eq.mp ((detRep t).map_isConj hconj),
    ← isConj_iff_eq.mp ((cyclo K ℓ).map_isConj hconj)]
  exact hv Φ

variable {k : Fld} [NumberField k]

/-- The central character is trivial in unramified unitary Satake normalization. -/
def TrivialCentral (π : CF k) : Prop :=
  ∀ᶠ v in cofinite, (satI {π} v).prod = 1

theorem det_eq_cyclo (cheb : FiniteChebotarev k)
    (hf : FrobeniusExistsAtEveryPlace) (corresp : CorrespondenceFinite k)
    (forms : Forms) {π : CF k} (hp : NumberFieldES.ParallelTwo π)
    (hone : TrivialCentral π) {P : Pair k ℂ} (hm : Belongs P π)
    (ψ : P.E →+* PadicAlgCl ℓ) {d : ℕ} {t : Rep k ℓ 2}
    (ht : Constituent P.A (fun e => ψ (P.toImageField e)) d t) (σ : GaloisGroup k) :
    (t σ).val.det = cyclo k ℓ σ :=
  det_eq_cyclo_system cheb hf (sat_card forms hp) hone hm.2 (corresp.compatible P) ψ ht σ

theorem det_eq_one_inertia (cheb : FiniteChebotarev k)
    (hf : FrobeniusExistsAtEveryPlace) (corresp : CorrespondenceFinite k)
    (forms : Forms) {π : CF k} (hp : NumberFieldES.ParallelTwo π)
    (hone : TrivialCentral π) {P : Pair k ℂ} (hm : Belongs P π)
    (ψ : P.E →+* PadicAlgCl ℓ) {d : ℕ} {t : Rep k ℓ 2}
    (ht : Constituent P.A (fun e => ψ (P.toImageField e)) d t)
    {v : Place k} (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    {p : Ideal (𝓞 (AlgebraicClosure k))} [p.IsPrime] [p.LiesOver v.asIdeal]
    (σ : GaloisGroup k) (hi : ∀ x : 𝓞 (AlgebraicClosure k), σ • x - x ∈ p) :
    (t σ).val.det = 1 := by
  rw [det_eq_cyclo cheb hf corresp forms hp hone hm ψ ht, cyclo_at_inertia away σ hi]

/-- Transfer inertia from the common algebraic closure to the closure used for Tate modules. -/
theorem cyclo_on_common_inertia (c : Qb ≃ₐ[k] AlgebraicClosure k)
    {p : Ideal (𝓞 Qb)} [p.IsPrime] (away : (ℓ : 𝓞 Qb) ∉ p)
    (σ : Gal(Qb/k)) (hi : σ ∈ p.inertia Gal(Qb/k)) :
    cyclo k ℓ (c.autCongr σ) = 1 := by
  let f : 𝓞 (AlgebraicClosure k) →+* 𝓞 Qb := (RingOfIntegers.mapAlgEquiv c.symm).toRingEquiv.toRingHom
  let q := p.comap f
  have hq : (ℓ : 𝓞 (AlgebraicClosure k)) ∉ q := by
    change f _ ∉ p
    rwa [map_natCast]
  have hh : ∀ x : 𝓞 (AlgebraicClosure k), (c.autCongr σ) • x - x ^ (1 : ℕ) ∈ q := by
    intro x
    have he : f ((c.autCongr σ) • x) = σ • f x := by
      apply RingOfIntegers.coe_injective
      change c.symm (c (σ (c.symm (x : AlgebraicClosure k)))) = σ (c.symm (x : AlgebraicClosure k))
      rw [c.symm_apply_apply]
    change f _ ∈ p
    rw [pow_one, map_sub, he]
    exact hi (f x)
  change algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
    (cyclotomicCharacter (AlgebraicClosure k) ℓ (c.autCongr σ).toRingEquiv).val = _
  rw [cyclotomic_eval q hq _ 1 hh, Nat.cast_one, map_one]

theorem det_cohomology_of_det_eq_cyclo {t : Rep k ℓ 2}
    (hdet : ∀ σ, (t σ).val.det = cyclo k ℓ σ)
    (c : Qb ≃ₐ[k] AlgebraicClosure k) {p : Ideal (𝓞 Qb)} [p.IsPrime]
    (away : (ℓ : 𝓞 Qb) ∉ p) (σ : Gal(Qb/k)) (hi : σ ∈ p.inertia Gal(Qb/k)) :
    (cohomology c t.toMonoidHom σ).val.det = 1 := by
  change ((t (c.autCongr σ))⁻¹).val.transpose.det = 1
  rw [Matrix.det_transpose, ← map_inv, hdet, map_inv, cyclo_on_common_inertia c away σ hi, inv_one]

theorem det_cohomology_inertia (cheb : FiniteChebotarev k)
    (hf : FrobeniusExistsAtEveryPlace) (corresp : CorrespondenceFinite k)
    (forms : Forms) {π : CF k} (hp : NumberFieldES.ParallelTwo π)
    (hone : TrivialCentral π) {P : Pair k ℂ} (hm : Belongs P π)
    (ψ : P.E →+* PadicAlgCl ℓ) {d : ℕ} {t : Rep k ℓ 2}
    (ht : Constituent P.A (fun e => ψ (P.toImageField e)) d t)
    (c : Qb ≃ₐ[k] AlgebraicClosure k) {v : Place k} (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    {p : Ideal (𝓞 Qb)} [p.IsPrime] [p.LiesOver v.asIdeal]
    (σ : Gal(Qb/k)) (hi : σ ∈ p.inertia Gal(Qb/k)) :
    (cohomology c t.toMonoidHom σ).val.det = 1 := by
  refine det_cohomology_of_det_eq_cyclo (det_eq_cyclo cheb hf corresp forms hp hone hm ψ ht)
    c ?_ σ hi
  rw [← map_natCast (algebraMap (𝓞 k) (𝓞 Qb)), ← Ideal.mem_of_liesOver p v.asIdeal]
  exact away


/-- The last conjunct of the upstream dictionary supplies absolute lifts. -/
theorem frobenius_exists : FrobeniusExistsAtEveryPlace :=
  Results.words.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end ESDeter
end
