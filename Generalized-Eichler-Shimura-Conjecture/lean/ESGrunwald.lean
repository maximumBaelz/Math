import ESWangGal
import ESChartContinuity
import ESVarietyExtension

/-!
# Reduction of finite-place Grunwald–Wang to separation of principal powers

The arithmetic hypothesis concerns only elements of the multiplicative group,
adelic neighbourhoods and powers. The transition to complex characters, all
changes of the chosen primes and the change of algebraic closure are proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.Wang
open NumberField Filter Topology CharactersWithLocalConditions
open NumberFieldES.GoodReduction (AbsGal Place PrimeAbove Decomp GrunwaldWang wangExponent)
open AutomorphicRepresentationsGL (plE)
open scoped Pointwise

variable (K : Type) [Field K] [NumberField K]

/-- Principal-power separation in a copy of K in the algebraic closure of ℚ. -/
def PowerLaw : Prop :=
  ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* K) ∧
    ∀ S : Finset (Place k), ∀ n : ℕ, n ≠ 0 → PowerSeparation S n

theorem grunwald_wang (hlaw : PowerLaw K) : GrunwaldWang K := by
  classical
  obtain ⟨k,hk,⟨σ⟩,hlaw⟩ := hlaw
  obtain ⟨b, ε, r, ll⟩ := Results.words.2.1.2.2.1
  have choices := (Results.words.2.2.2.2.2.1 b ε r ll K).2
  obtain ⟨τ,J,hJ,hτ⟩ := choices.2.1 k σ
  have forms := (Results.words.2.2.2.2.1 b ε r ll k K σ).1
  let j := RingOfIntegers.mapRingEquiv J
  let e : Gal k ≃* AbsGal K := k.fixingSubgroupEquiv.trans τ
  obtain ⟨hc,hc',he⟩ := chart_change J e (fun g z => hτ _ z)
  let ι : Place k ≃ Place K := (plE σ).symm
  intro P S n hn χ hχ
  let Q (u : Place k) := (P (ι u)).val.comap j
  have hm (u : Place k) : (Q u).IsMaximal := by
    have := (P (ι u)).property.1
    unfold Q j
    infer_instance
  have hp (u : Place k) : (Q u).under (𝓞 k) = u.asIdeal := by
    have := (P (ι u)).property.2
    have hσ : u.asIdeal = (ι u).asIdeal.comap (RingOfIntegers.mapRingEquiv σ) := by
      simpa [ι] using (forms.places (ι u)).1
    rw [hσ, Ideal.over_def (P (ι u)).val (ι u).asIdeal]
    ext z
    change j (algebraMap (𝓞 k) Zb z) ∈ (P (ι u)).val ↔
      algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) (RingOfIntegers.mapRingEquiv σ z) ∈ (P (ι u)).val
    have hj : j (algebraMap (𝓞 k) Zb z) =
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) (RingOfIntegers.mapRingEquiv σ z) :=
      RingOfIntegers.ext (hJ z.val)
    rw [hj]
  let f (u : Place k) : AutomorphyLiftingStatement.loc k (Q u) →* Decomp (P (ι u)) :=
    (e.toMonoidHom.comp (globalIncl k (Q u))).codRestrict _ (fun g =>
      (he (P (ι u)).val (globalIncl k (Q u) g)).mp g.property.1)
  have cf (u : Place k) : Continuous (f u) := by
    have h : Continuous (globalIncl k (Q u)) :=
      continuous_subtype_val.subtype_mk (fun g => g.property.2)
    exact (hc.comp h).subtype_mk (fun g => (f u g).property)
  let T := S.map ι.symm.toEmbedding
  have hT (u : Place k) : u ∈ T ↔ ι u ∈ S := by
    rw [show T = S.map ι.symm.toEmbedding from rfl, Finset.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa using hv
    · intro hu
      exact ⟨ι u,hu,ι.symm_apply_apply _⟩
  let ξ (u : Place k) := (χ (ι u)).comp (f u)
  obtain ⟨ψ,hψ,hnψ,hres⟩ := field_extension hn (hlaw T n hn) Q hm hp ξ (by
    intro u hu
    have h := hχ (ι u) ((hT u).mp hu)
    exact ⟨h.1.preimage (cf u),fun g => h.2 (f u g)⟩)
  refine ⟨ψ.comp e.symm.toMonoidHom, hψ.preimage hc', fun g => hnψ _, ?_⟩
  intro v hv
  obtain ⟨u,rfl⟩ := ι.surjective v
  intro g
  let t := e.symm g.val
  have ht : t.val ∈ Dec (Q u) := by
    apply (he _ t).mpr
    change e (e.symm g.val) ∈ Decomp (P (ι u))
    rw [e.apply_symm_apply]
    exact g.property
  let a : AutomorphyLiftingStatement.loc k (Q u) := ⟨t.val,ht,t.property⟩
  have ha : f u a = g := Subtype.ext (e.apply_symm_apply g.val)
  exact (hres u ((hT u).mpr hv) a).trans (congrArg (χ (ι u)) ha)

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.grunwald_wang

namespace NumberFieldES.GoodReduction
open Module
open MainClauses.AbelianCuspForms (AbelianVariety)
variable {K : Type} [Field K] [NumberField K] (B : AbelianVariety K) (A : InertiaData.{0,0} K)

theorem corollary5_from_powers {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput) (sep : Wang.PowerLaw K) :
    (∀ n ∈ GoodDegrees (GoodOver B), A.M₀ ∣ n) ∧
    (∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀))) ∧
    (¬ 8 ∣ A.M₀ → IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀) :=
  corollary5_for_variety B A H models theory (Wang.grunwald_wang K sep)

theorem corollary5_rational_from_powers {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput)
    (hE : finrank ℚ E = 1) (sep : Wang.PowerLaw K) :
    A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀ :=
  corollary5_for_rational_centre B A H models theory hE (Wang.grunwald_wang K sep)

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.corollary5_from_powers
#print axioms NumberFieldES.GoodReduction.corollary5_rational_from_powers