import ESCyclic
import ESComparison

/-!
# From the special fibres to Corollary 5

At each bad place the same block represents inertia and the chosen lift of
Frobenius. Compatibility of the decomposition-group quotient and inertia
allows the local splitting to produce a character for Grunwald–Wang.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace NumberFieldES.GoodReduction

open Module NumberField ESFrobenius NumberFieldES.Block Matrix

variable {K : Type} [Field K] [NumberField K]

/-- Local arithmetic and geometric data before the centrality argument.
The residue-field cardinality determines the Frobenius power. The map
from the decomposition group restricts to the prescribed inertia action. -/
structure GeometricPlace (E : Type) [Field E] [NumberField E]
    (A : InertiaData.{0,0} K) (v : Place K) where
  p : ℕ
  f : ℕ
  prime : p.Prime
  norm : Ideal.absNorm v.asIdeal = p ^ f
  Ω : Type
  [fieldΩ : Field Ω]
  [algΩ : Algebra E Ω]
  [closedΩ : IsAlgClosed Ω]
  D : Type
  [ringD : Ring D]
  [rationalD : Algebra ℚ D]
  [algD : Algebra E D]
  [dimD : FiniteDimensional ℚ D]
  [towerD : IsScalarTower ℚ E D]
  S : Type
  [ringS : Ring S]
  [rationalS : Algebra ℚ S]
  R : Type
  [ringR : Ring R]
  [nontrivialR : Nontrivial R]
  [algR : Algebra E R]
  [rationalR : Algebra ℚ R]
  a : ℚ
  b : ℚ
  ha : a ≠ 0
  hb : b ≠ 0
  fibre : Fibre E Ω D S R (A.image v) (symbolCSA a b ha hb) (p ^ f)
  G : Type
  [groupG : Group G]
  [topologyG : TopologicalSpace G]
  [topGroupG : IsTopologicalGroup G]
  [compactG : CompactSpace G]
  [disconnectedG : TotallyDisconnectedSpace G]
  seq : GroupExtension (A.image v) G profiniteZ.{0}
  proj : Continuous seq.rightHom
  quotient : Decomp (A.prime v) →* G
  continuous : Continuous quotient
  restrict : ∀ g, quotient (inertiaInclusion (A.prime v) g) = seq.inl (A.action v g)
  J : G
  lift : seq.rightHom J = arithmetic
  block : G →* Mat Ω
  inertia : ∀ x, block (seq.inl x) = fibre.r (fibre.X x)
  frobenius : block J = fibre.r fibre.j
  wild : Subgroup (A.image v)
  [normal : wild.Normal]
  pgroup : IsPGroup p wild
  [tameCyclic : IsCyclic (A.image v ⧸ wild)]
  tame : ∀ x, QuotientGroup.mk' wild (seq.conjAct J x) =
    (QuotientGroup.mk' wild x) ^ (p ^ f)

namespace GeometricPlace

attribute [instance] fieldΩ algΩ closedΩ ringD rationalD algD dimD towerD
  ringS rationalS ringR nontrivialR algR rationalR groupG topologyG topGroupG
  compactG disconnectedG normal tameCyclic

variable {E : Type} [Field E] [NumberField E]
    {A : InertiaData.{0,0} K} {v : Place K} (B : GeometricPlace E A v)

/-- Input of local class field theory and reciprocity, with the Hamilton
quaternion at the residue prime and infinity. -/
def BrauerInput : Prop :=
  ∀ n : ℕ, 2 < n → ∃ I : NumberFieldES.Brauer.LocalTheory (CyclotomicField n ℚ),
    I.HamiltonAt B.p (symbolCSA B.a B.b B.ha B.hb)

/-- The two obstructions in the group calculation follow from the fibre
calculation. In particular the Frobenius obstruction is transferred from the
common matrix block by faithfulness after scalar extension. -/
theorem local_conclusions (localTheory : B.BrauerInput) :
    IsCyclic (A.image v) ∧ IsMulCommutative B.G ∧
    ordCompl[B.p] (A.order v) ∣ Ideal.absNorm v.asIdeal - 1 ∧
    ExtendsInertia (A.prime v) (A.action v) := by
  let _ : CharZero B.Ω := Algebra.charZero_of_charZero E B.Ω
  let _ : TopologicalSpace (A.image v) := ⊥
  let _ : DiscreteTopology (A.image v) := ⟨rfl⟩
  have cmp := comparison_of_local_theory E B.Ω (f := B.f) B.prime localTheory
  obtain ⟨hc, hd, ha, _, r, hr, hri, _⟩ := B.fibre.local_structure B.prime cmp
    B.seq B.proj B.J B.lift B.block B.inertia B.frobenius B.wild B.pgroup B.tame
  refine ⟨hc, ha, ?_, extends_of_retraction _ B.quotient B.continuous B.seq.inl B.restrict r hr hri⟩
  rw [B.norm]
  exact hd

/-- Apply the descended trace to a generator. -/
theorem generator_trace (localTheory : B.BrauerInput) :
    ∃ (ζ : B.Ω) (t : E), IsPrimitiveRoot ζ (A.order v) ∧
      algebraMap E B.Ω t = ζ + ζ⁻¹ := by
  let _ : CharZero B.Ω := Algebra.charZero_of_charZero E B.Ω
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (B.local_conclusions localTheory).1
  obtain ⟨t, ζ, hz, ht, _⟩ := cyclotomic_trace B.fibre.r B.fibre.base B.fibre.X
    ((faithful_base B.fibre.r B.fibre.base).comp B.fibre.inj) B.fibre.det x
  rw [hx] at hz
  exact ⟨ζ, t, hz, ht⟩

theorem totient_bound (localTheory : B.BrauerInput) :
    (A.order v).totient ∣ 2 * finrank ℚ E := by
  obtain ⟨ζ, t, hζ, ht⟩ := B.generator_trace localTheory
  exact totient_dvd_twice_degree (A.order_pos v).ne' hζ ht

theorem tame_of_large_prime (localTheory : B.BrauerInput) (hp : 2 * finrank ℚ E + 1 < B.p) :
    ¬ B.p ∣ A.order v :=
  large_prime_not_dvd_inertia B.prime Module.finrank_pos (B.totient_bound localTheory) hp

/-- At a residue prime excluded by the degree of E the entire inertia
order is tame, so it divides the order of the residue multiplicative group. -/
theorem tame_order (localTheory : B.BrauerInput) (hp : ¬ B.p - 1 ∣ 2 * finrank ℚ E) :
    ¬ B.p ∣ A.order v ∧ B.wild = ⊥ ∧ A.order v ∣ Ideal.absNorm v.asIdeal - 1 := by
  have h := prime_not_dvd_inertia B.prime (B.totient_bound localTheory) hp
  have hd := (B.local_conclusions localTheory).2.2.1
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ B.prime).mpr (Or.inr h)] at hd
  refine ⟨h, eq_bot_iff.mpr ?_, hd⟩
  intro x hx
  obtain ⟨n, hn⟩ := B.pgroup ⟨x, hx⟩
  have hpow : x ^ B.p ^ n = 1 := congrArg B.wild.subtype hn
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes ((B.prime.coprime_iff_not_dvd.mpr h).pow_left n)
      (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_natCard x)))

/-- The dual of the two-dimensional block has no fixed vector at a bad
place. The conclusion persists under a coefficient embedding. -/
theorem dual_no_fixed {L : Type*} [Field L] (ι : B.Ω →+* L) {x : A.image v} (hx : x ≠ 1)
    (z : Fin 2 → L)
    (hz : ((B.fibre.r (B.fibre.X x⁻¹)).map ι)ᵀ *ᵥ z = z) : z = 0 := by
  let _ : CharZero B.Ω := Algebra.charZero_of_charZero E B.Ω
  let ρ := B.fibre.r.toMonoidHom.comp B.fibre.X
  have hi : Function.Injective ρ := (faithful_base B.fibre.r B.fibre.base).comp B.fibre.inj
  have ht : (ρ x⁻¹).trace ≠ 2 := by
    intro e
    exact hx (inv_eq_one.mp (ESWild.eq_one_of_trace_two ρ hi B.fibre.det e))
  have hd : (ρ x⁻¹).det = 1 := B.fibre.det x⁻¹
  have hdet : (ρ x⁻¹ - 1).det ≠ 0 := by
    intro h
    apply ht
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_two] at h hd ⊢
    norm_num at h
    linear_combination hd - h
  have hdet' : (((ρ x⁻¹).map ι)ᵀ - 1).det ≠ 0 := by
    rw [← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.det_transpose,
      ← RingHom.mapMatrix_apply, ← map_one ι.mapMatrix, ← map_sub, ← RingHom.map_det]
    exact (map_ne_zero_iff _ ι.injective).mpr hdet
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet'
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  exact hz

/-- An intertwining matrix identifies the constituent with the common
block on inertia. Transposing its relation handles the dual action. -/
theorem dual_fixed_space {L I : Type*} [Field L] [Group I] (hv : v ∈ A.bad)
    (ι : B.Ω →+* L) (q : I →* A.image v) (hq : Function.Surjective q)
    (τ : I → Mat L) (C : Mat L) (hC : IsUnit C)
    (hτ : ∀ i, τ i * C = C * (B.fibre.r (B.fibre.X (q i))).map ι)
    (U : Submodule L (Fin 2 → L))
    (hU : ∀ z ∈ U, ∀ i : I, (τ i⁻¹)ᵀ *ᵥ z = z) : Subsingleton U := by
  obtain ⟨g, hg⟩ := (A.mem_bad v).mp hv
  obtain ⟨i, hi⟩ := hq (A.action v g)
  have hn : q i ≠ 1 := hi ▸ hg
  have he := congrArg Matrix.transpose (hτ i⁻¹)
  rw [map_inv, transpose_mul, transpose_mul] at he
  have zero (z : U) : z.val = 0 := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_transpose C).mpr hC)
    rw [Matrix.mulVec_zero]
    apply B.dual_no_fixed ι hn
    rw [Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, hU z.val z.property i]
  exact ⟨fun z w => Subtype.ext ((zero z).trans (zero w).symm)⟩

/-- For the zero inertia-invariant space, the determinant polynomial is
identically one independently of the Frobenius endomorphism. -/
theorem inverse_factor_one {L U : Type*} [Field L] [Infinite L] [AddCommGroup U]
    [Module L U] [Subsingleton U] (F : Module.End L U) (Q : Polynomial L)
    (hQ : ∀ T, Q.eval T = LinearMap.det (1 - T • F)) : Q = 1 := by
  apply Polynomial.funext
  intro T
  rw [hQ, LinearMap.det_eq_one_of_subsingleton, Polynomial.eval_one]

end GeometricPlace

namespace InertiaData

variable {E : Type} [Field E] [NumberField E] (A : InertiaData.{0,0} K)
    (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (localTheory : ∀ v hv, (models v hv).BrauerInput)

include models localTheory in
theorem local_input_of_fibres : A.LocalInput := by
  intro v hv
  obtain ⟨hc, _, _, h⟩ := (models v hv).local_conclusions (localTheory v hv)
  exact ⟨hc, h⟩

include models localTheory in
/-- The cyclic extension and lower bound, without assuming cyclic inertia
or a lift of the inertia character at any place. -/
theorem corollary5_of_fibres (gw : GrunwaldWang K) {Good : Extension K → Prop}
    (hnos : A.ReductionCriterion Good) :
    (∀ n ∈ GoodDegrees Good, A.M₀ ∣ n) ∧
    (∃ L : Extension K, CyclicField L ∧ Good L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀))) ∧
    (¬ 8 ∣ A.M₀ → IsLeast (GoodDegrees Good) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ Good L ∧ finrank K L = A.M₀) :=
  A.corollary5 gw (A.local_input_of_fibres models localTheory) hnos

include models localTheory in
/-- Degree-one centre, allowing any chosen realization of the rational field. -/
theorem rational_of_fibres (hg : finrank ℚ E = 1) (gw : GrunwaldWang K)
    {Good : Extension K → Prop} (hnos : A.ReductionCriterion Good) :
    A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees Good) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ Good L ∧ finrank K L = A.M₀ := by
  have hd : A.M₀ ∣ 12 := by
    apply Finset.lcm_dvd
    intro v hv
    apply rational_order_dvd_twelve
    simpa [hg] using (models v hv).totient_bound (localTheory v hv)
  have h8 : ¬ 8 ∣ A.M₀ := fun h => (by decide : ¬ 8 ∣ 12) (h.trans hd)
  exact ⟨hd, (A.corollary5_of_fibres models localTheory gw hnos).2.2 h8⟩

end InertiaData

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.GeometricPlace.local_conclusions
#print axioms NumberFieldES.GoodReduction.GeometricPlace.tame_order
#print axioms NumberFieldES.GoodReduction.GeometricPlace.dual_no_fixed
#print axioms NumberFieldES.GoodReduction.GeometricPlace.dual_fixed_space
#print axioms NumberFieldES.GoodReduction.GeometricPlace.inverse_factor_one
#print axioms NumberFieldES.GoodReduction.GeometricPlace.generator_trace
#print axioms NumberFieldES.GoodReduction.GeometricPlace.tame_of_large_prime
#print axioms NumberFieldES.GoodReduction.InertiaData.corollary5_of_fibres
#print axioms NumberFieldES.GoodReduction.InertiaData.rational_of_fibres
