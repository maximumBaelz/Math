import ESDeter04

/-!
Finite-level Chebotarev from the upstream logarithmic equidistribution theorem.

The regular permutation representation realizes a finite quotient in a unitary
group. Since the image is finite, the indicator of a conjugacy class is continuous.
It has positive Haar average, whereas any sequence supported on only finitely
many primes has logarithmic mean zero. For an arbitrary finite Galois extension,
we construct the quotient on the global Langlands group by restricting its
Galois projection. We choose the Weil elements above the primes explicitly,
taking inverses to pass from arithmetic to geometric Frobenius.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField Filter MeasureTheory Topology
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.ArithmeticGeometry
open MainClauses.ArithmeticGeometry.Transfer (Grp)
open scoped Classical Pointwise
namespace ESDeter
attribute [-instance] IntermediateField.isScalarTower_of_isScalarTower
attribute [-instance] ArtinAllFields.EF.MC.TupleDescent.DescentTheorem₂.topRing
attribute [-instance] ArtinAllFields.EF.MC.TupleDescent.DescentTheorem₂.unifGroup

variable {k : Fld} [NumberField k] {D : LocalLanglandsTheory.Datum}


theorem mean_eq_zero {K : Type} [Field K] [NumberField K]
    {a : RamanujanSelberg.Pl K → ℂ} {m : ℂ}
    (h : Joint.HasLogarithmicMean a m) (ha : ∀ᶠ v in cofinite, a v = 0) : m = 0 := by
  let b (v : RamanujanSelberg.Pl K) : ℂ := a v * Real.log (RamanujanSelberg.q v) / RamanujanSelberg.q v
  have hf : {v | a v ≠ 0}.Finite := ha
  obtain ⟨M, hM⟩ := (hf.image RamanujanSelberg.q).bddAbove
  have hlim : Tendsto (fun x : ℝ => (∑ᶠ v, b v) / (Real.log x : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (tendsto_const_nhds (x := ∑ᶠ v, b v)).mul
        ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop))
  apply tendsto_nhds_unique h
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop M] with x hx
  congr 1
  apply finsum_congr
  intro v
  by_cases hv : RamanujanSelberg.q v ≤ x
  · simp [hv, b]
  · have hzero : a v = 0 := by
      by_contra e
      exact hv ((hM (Set.mem_image_of_mem RamanujanSelberg.q e)).trans hx)
    simp [hv, b, hzero]

theorem conj_hit {n : ℕ} {ρ : Param.Rep D k n} [Finite (Joint.image ρ)]
    {g : RamanujanSelberg.Pl k → Joint.image ρ} (hg : Joint.Distribution ρ g)
    (a : Joint.image ρ) {P : RamanujanSelberg.Pl k → Prop} (hp : ∀ᶠ v in cofinite, P v) :
    ∃ v, P v ∧ IsConj (g v) a := by
  let H := Joint.image ρ
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let M : TopologicalSpace.PositiveCompacts H := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure M
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := M)⟩
  let S : Set H := {y | IsConj y a}
  let f : H → ℂ := S.indicator fun _ => 1
  have hc : ∀ x y : H, f (x * y * x⁻¹) = f y := by
    intro x y
    have hxy : IsConj y (x * y * x⁻¹) := isConj_iff.mpr ⟨x, rfl⟩
    have he : x * y * x⁻¹ ∈ S ↔ y ∈ S := ⟨hxy.trans, hxy.symm.trans⟩
    simp only [f, Set.indicator, he]
  have he := hg.logarithmic μ f (continuous_of_discreteTopology) hc
  by_contra! h
  have hzero : ∀ᶠ v in cofinite, f (g v) = 0 := by
    filter_upwards [hp] with v hv
    exact Set.indicator_of_notMem (show g v ∉ S from h v hv) (fun _ => (1 : ℂ))
  have hpos : 0 < μ S := (isOpen_discrete S).measure_pos μ ⟨a, IsConj.refl a⟩
  have hpos' : 0 < μ.real S := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hz := mean_eq_zero he hzero
  rw [show f = S.indicator (fun _ => (1 : ℂ)) from rfl, integral_indicator
    (isOpen_discrete S).measurableSet, setIntegral_const] at hz
  exact (smul_ne_zero hpos'.ne' one_ne_zero) hz

def permUnit (n : ℕ) : Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun σ := ⟨Matrix.permMatrixHom σ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.permMatrixHom_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩
  map_one' := Subtype.ext (map_one Matrix.permMatrixHom)
  map_mul' _ _ := Subtype.ext (map_mul Matrix.permMatrixHom _ _)

theorem permUnit_inj (n : ℕ) : Function.Injective (permUnit n) := by
  intro σ τ h
  have he : (σ⁻¹).permMatrix ℂ = (τ⁻¹).permMatrix ℂ := congrArg Subtype.val h
  apply inv_injective
  ext i
  let q : Fin n → ℂ := fun j => if σ⁻¹ i = j then 1 else 0
  have hq := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A.mulVec q i) he
  simp only [Matrix.permMatrix_mulVec, Function.comp_apply, q, ite_true] at hq
  split_ifs at hq with h'
  · exact congrArg Fin.val h'
  · exact (one_ne_zero hq).elim

theorem regUnit (G : Type) [Group G] [Finite G] :
    ∃ (n : ℕ) (u : G →* Matrix.unitaryGroup (Fin n) ℂ), Function.Injective u := by
  let := Fintype.ofFinite G
  let i := (Fintype.equivFin G).permCongrHom
  exact ⟨_, (permUnit _).comp (i.toMonoidHom.comp (MulAction.toPermHom G G)),
    (permUnit_inj _).comp (i.injective.comp (MulAction.toPerm_injective (α := G) (β := G)))⟩

/-- Every conjugacy class occurs outside any prescribed finite set of places. -/
theorem finite_quotient_hit {G : Type} [Group G] [Finite G]
    (joint : Joint.Sums D k) (s : Grp D k →* G) (hs : Function.Surjective s)
    (ho : IsOpen (s.ker : Set (Grp D k)))
    (z : RamanujanSelberg.Pl k → Grp D k) (hz : ∀ v, Joint.IsFrobenius v (z v))
    (a : G) {P : RamanujanSelberg.Pl k → Prop} (hp : ∀ᶠ v in cofinite, P v) :
    ∃ v, P v ∧ IsConj (s (z v)) a := by
  obtain ⟨n, u, hu⟩ := regUnit G
  have hc : Continuous (u.comp s) := by
    apply continuous_of_continuousAt_one
    refine (continuousAt_const (y := (u.comp s) 1)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds s.ker.one_mem] with x hx
    change u (s x) = u (s 1)
    rw [map_one, show s x = 1 from hx]
  let ρ : Param.Rep D k n := ⟨u.comp s, hc⟩
  have hf : (ρ.toMonoidHom.range : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite := by
    apply (Set.finite_range u).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨s x, rfl⟩
  have he : (Joint.image ρ : Set (Matrix.unitaryGroup (Fin n) ℂ)) =
      (ρ.toMonoidHom.range : Set (Matrix.unitaryGroup (Fin n) ℂ)) := by
    rw [Joint.image, Subgroup.topologicalClosure_coe, hf.isClosed.closure_eq]
  have hφ : Finite (Joint.image ρ) :=
    (show (Joint.image ρ : Set (Matrix.unitaryGroup (Fin n) ℂ)).Finite by rw [he]; exact hf).to_subtype
  obtain ⟨t, rfl⟩ := hs a
  obtain ⟨v, hv, hconj⟩ := conj_hit ((joint.single n ρ).1 z hz) (Joint.toImage ρ t) hp
  obtain ⟨c, hc'⟩ := isConj_iff.mp hconj
  have hcm : c.val ∈ (ρ.toMonoidHom.range : Set (Matrix.unitaryGroup (Fin n) ℂ)) := he ▸ c.property
  obtain ⟨w, hw⟩ := hcm
  have hcw : c = Joint.toImage ρ w := Subtype.ext hw.symm
  rw [hcw, ← map_mul, ← map_inv, ← map_mul] at hc'
  exact ⟨v, hv, isConj_iff.mpr ⟨s w, hu (by
    rw [← map_mul, ← map_inv, ← map_mul]
    exact congrArg Subtype.val hc')⟩⟩

open IsDedekindDomain
open MainClauses.AbelianCuspForms (Place)
open AbelianMotives.ClassicalResults₂.WeightOneSystems
variable {L : Type} [Field L] [NumberField L] [Algebra k L] [IsGalois k L]

omit [IsGalois k L] in
theorem unram_cofinite : ∀ᶠ v : Place k in cofinite, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  have hne : differentIdeal (𝓞 k) (𝓞 L) ≠ 0 := differentIdeal_ne_bot
  have hfin := (Ideal.finite_factors hne).image (HeightOneSpectrum.under (𝓞 k))
  refine eventually_cofinite.mpr (hfin.subset ?_)
  intro v hv
  by_contra h
  apply hv
  intro W hW hWv
  apply not_dvd_differentIdeal_iff.mp
  intro hdiv
  have hw0 : W ≠ ⊥ := by
    intro e
    have hbot := hWv.over
    rw [e, Ideal.under_bot] at hbot
    exact v.ne_bot hbot
  exact h ⟨⟨W, hW, hw0⟩, hdiv, HeightOneSpectrum.ext hWv.over.symm⟩

theorem has_frob_conj {v : Place k} {σ τ : Gal(L/k)} (hσ : FrobAbove v σ) (h : IsConj σ τ) :
    FrobAbove v τ := by
  obtain ⟨w, hw, hs⟩ := hσ
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  have hv : (g • w.asIdeal).under (𝓞 k) = v.asIdeal :=
    (Ideal.under_smul _ _ _).trans (congrArg HeightOneSpectrum.asIdeal hw)
  have hne : g • w.asIdeal ≠ ⊥ := by
    intro e
    rw [e, Ideal.under_bot] at hv
    exact v.ne_bot hv.symm
  exact ⟨⟨g • w.asIdeal, inferInstance, hne⟩, HeightOneSpectrum.ext hv, hs.conj g⟩

def galHom (D : LocalLanglandsTheory.Datum) (k : Fld) :
    Grp D k →* Gal(Qb/k) :=
  k.fixingSubgroupEquiv.toMonoidHom.comp
    ((D.gal.comp ((CharactersWithLocalConditions.Gal k).comap D.gal).subtype).codRestrict
      k.fixingSubgroup (fun x => x.property))

omit [NumberField k] in
theorem galHom_surj : Function.Surjective (galHom D k) := by
  intro σ
  obtain ⟨z, hz⟩ := D.onto (k.fixingSubgroupEquiv.symm σ).val
  refine ⟨⟨z, show D.gal z ∈ k.fixingSubgroup by rw [hz]; exact Subtype.property _⟩, ?_⟩
  refine (k.fixingSubgroupEquiv.eq_symm_apply).mp ?_
  exact Subtype.ext hz

variable [Algebra L Qb] [IsScalarTower k L Qb]

def resHom (D : LocalLanglandsTheory.Datum) (k : Fld) (L : Type)
    [Field L] [Algebra k L] [IsGalois k L] [Algebra L Qb] [IsScalarTower k L Qb] :
    Grp D k →* Gal(L/k) := (AlgEquiv.restrictNormalHom L).comp (galHom D k)

omit [NumberField k] [NumberField L] in
theorem resHom_surj : Function.Surjective (resHom D k L) :=
  (AlgEquiv.restrictNormalHom_surjective Qb).comp galHom_surj

omit [NumberField k] in
theorem resHom_open : IsOpen ((resHom D k L).ker : Set (Grp D k)) := by
  have : FiniteDimensional k L := Module.Finite.of_restrictScalars_finite ℚ k L
  let b := Module.finBasis k L
  have he : ((resHom D k L).ker : Set (Grp D k)) =
      ⋂ i, {z : Grp D k | D.gal z.val (algebraMap L Qb (b i)) = algebraMap L Qb (b i)} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    have hm (x : L) : algebraMap L Qb ((resHom D k L z) x) =
        D.gal z.val (algebraMap L Qb x) :=
      AlgEquiv.restrictNormal_commutes (galHom D k z) L x
    change resHom D k L z = 1 ↔ _
    constructor
    · intro h i
      rw [← hm, h]
      rfl
    · intro h
      have heq : (resHom D k L z).toLinearEquiv.toLinearMap = LinearMap.id := by
        apply b.ext
        intro i
        exact (algebraMap L Qb).injective ((hm (b i)).trans (h i))
      exact AlgEquiv.ext (fun x => LinearMap.congr_fun heq x)
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    (D.isOpen (algebraMap L Qb (b i))).preimage continuous_subtype_val

theorem res_frob {v : Place k} (P : Ideal (𝓞 Qb)) (τ : Gal(Qb/k))
    (hmax : P.IsMaximal) (hlo : P.LiesOver v.asIdeal)
    (hf : ∀ x : 𝓞 Qb, τ • x - x ^ Ideal.absNorm v.asIdeal ∈ P) :
    FrobAbove v (AlgEquiv.restrictNormalHom L τ) := by
  have hov : (P.under (𝓞 L)).under (𝓞 k) = v.asIdeal :=
    (Ideal.under_under P).trans hlo.over.symm
  have hne : P.under (𝓞 L) ≠ ⊥ := by
    intro e
    rw [e, Ideal.under_bot] at hov
    exact v.ne_bot hov.symm
  refine ⟨⟨P.under (𝓞 L), inferInstance, hne⟩, HeightOneSpectrum.ext hov, ?_⟩
  intro x
  change algebraMap (𝓞 L) (𝓞 Qb)
    ((τ.restrictNormal L) • x - x ^ Nat.card (𝓞 k ⧸ (P.under (𝓞 L)).under (𝓞 k))) ∈ P
  have he : algebraMap (𝓞 L) (𝓞 Qb) ((τ.restrictNormal L) • x) =
      τ • (algebraMap (𝓞 L) (𝓞 Qb) x) := by
    apply RingOfIntegers.coe_injective
    exact AlgEquiv.restrictNormal_commutes τ L (x : L)
  rw [map_sub, map_pow, he, hov]
  exact hf _

theorem choose_joint_frob (po : Param.OverField D k) (ep : Exist k) (v : Place k) :
    ∃ z : Grp D k, Joint.IsFrobenius v z ∧ FrobAbove v ((resHom D k L z)⁻¹) := by
  obtain ⟨P, τ, hm, hlo, hf⟩ := ep.frobenius v
  let σ := (k.fixingSubgroupEquiv.symm τ).val
  obtain ⟨p, x, he⟩ := po.localMaps.2.1 P hm
  have hmem : σ ∈ WeilDeligneTheory.WW k (D.prime p x) := by
    rw [he]
    apply Subgroup.subset_closure
    refine ⟨(k.fixingSubgroupEquiv.symm τ).property, ?_⟩
    rw [← hlo.over]
    exact hf
  obtain ⟨-, l, -, hl⟩ := po.localMaps.1 p x
  let u : WeilDeligneTheory.WW k (D.prime p x) × LocalLanglandsTheory.SU2 :=
    (⟨σ⁻¹, Subgroup.inv_mem _ hmem⟩, 1)
  refine ⟨l u, ⟨p, x, σ⁻¹, 1, ?_, (hl u).1⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [he]
      exact Ideal.mem_of_liesOver P v.asIdeal a
    · intro a
      exact (τ⁻¹).commutes a
    · rw [he]
      refine ⟨0, 1, by norm_num, ?_⟩
      intro y
      rw [pow_one, pow_zero, pow_one]
      change (τ⁻¹ • y) ^ _ - y ∈ P
      simpa using P.neg_mem (hf (τ⁻¹ • y))
  · have heq : galHom D k (l u) = τ⁻¹ := by
      refine (k.fixingSubgroupEquiv.eq_symm_apply).mp ?_
      rw [map_inv]
      exact Subtype.ext (hl u).2
    change ((FrobAbove v) (((AlgEquiv.restrictNormalHom L) (galHom D k (l u)))⁻¹))
    rw [heq, map_inv, inv_inv]
    exact res_frob P τ hm hlo hf

theorem finite_chebotarev_from_joint (po : Param.OverField D k) (jo : Joint.Sums D k)
    (ep : Exist k) : FiniteChebotarev k := by
  intro E _ _ _ _ a P hp
  let i : E →ₐ[k] Qb := IsAlgClosed.lift
  let : Algebra E Qb := i.toAlgebra
  have : IsScalarTower k E Qb := IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  have : FiniteDimensional k E := Module.Finite.of_restrictScalars_finite ℚ k E
  choose z hz hzf using choose_joint_frob (L := E) po ep
  obtain ⟨v, ⟨hu, hv⟩, hc⟩ := finite_quotient_hit jo (resHom D k E)
    resHom_surj resHom_open z hz a⁻¹ ((unram_cofinite (k := k) (L := E)).and hp)
  obtain ⟨b, hb⟩ := isConj_iff.mp hc
  refine ⟨v, hu, has_frob_conj (hzf v) (isConj_iff.mpr ⟨b, ?_⟩), hv⟩
  simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv hb

/-- The three public upstream statements suffice for the finite Chebotarev input. -/
theorem finite_chebotarev : FiniteChebotarev k := by
  have gc : GlobalCorrespondence :=
    Results.cusp_forms_equiv_irreducible_representations.1.1.1
  obtain ⟨D, hD⟩ := gc.2.1
  have hname := ((Results.riemann_hypothesis_automorphic_and_sato_tate.2.2.1 k).2 D hD).1
  have ep : EveryPlace := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1
  exact finite_chebotarev_from_joint (gc.2.2 D hD k) hname.2.1 (ep k).1

#print axioms finite_chebotarev_from_joint
#print axioms finite_chebotarev
end ESDeter
end
