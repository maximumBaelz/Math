import ESGoodOn
import ESArithmeticReduction
set_option autoImplicit false
set_option maxHeartbeats 675000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix Module
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData Rec)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open scoped Classical Pointwise
namespace NumberFieldES
open GoodReduction Upstream
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {d : ℕ} {I : Ideal (𝓞 k)}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]


open TateAction
def DegreesOn {K : Type} [Field K] [NumberField K] (B : AbelianVariety K)
    (A : InertiaData.{0,0} K) (T : Set (GoodReduction.Place K)) : Prop :=
    (∀ n ∈ GoodDegrees (GoodOn B T), A.MOn T ∣ n) ∧
    (∃ L : GoodReduction.Extension K, CyclicField L ∧ GoodOn B T L ∧
      (finrank K L = A.MOn T ∨ (8 ∣ A.MOn T ∧ finrank K L = 2 * A.MOn T))) ∧
    (¬ 8 ∣ A.MOn T → IsLeast (GoodDegrees (GoodOn B T)) (A.MOn T) ∧
      ∃ L : GoodReduction.Extension K, CyclicField L ∧ GoodOn B T L ∧ finrank K L = A.MOn T)

/-- No local geometry is supplied. The set on which good reduction
is imposed may be chosen after the inertia quotients have been fixed. -/
theorem cyclic_outside (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (hw : Trivial π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M) :
    ∃ (p : ℕ) (A : InertiaData.{0,0} k), p.Prime ∧
      Nonempty (TateImages P.A A) ∧ (∀ v, v ∈ A.bad ↔ ¬ GoodReductionAt P.A v) ∧
      {v | ResidualPlace π P D I v}.Finite ∧
      (∀ v, ResidualPlace π P D I v → (p : 𝓞 k) ∈ v.asIdeal) ∧
      ∀ T : Set (GoodReduction.Place k), (∀ v ∈ T, ¬ ResidualPlace π P D I v) →
        DegreesOn P.A A T ∧ (finrank ℚ P.E = 1 → A.MOn T ∣ 12 ∧
          IsLeast (GoodDegrees (GoodOn P.A T)) (A.MOn T) ∧
          ∃ L : GoodReduction.Extension k, CyclicField L ∧ GoodOn P.A T L ∧
            finrank k L = A.MOn T) := by
  let _ : NumberField P.E := h.matched.2.2.1
  have hb := h.matched.1
  have hi := h.matched.2.2.2.2.1
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp hb
  have ram := ramification_of_trivial law st hp h M ha hw
  have all (v : GoodReduction.Place k) := principal_or_residual hp h M ll link hw ram v
  obtain ⟨p,fp,ns⟩ := ram
  obtain ⟨A,⟨H⟩,ho,hbad,_⟩ := tate_images_full (K := ↥k) P.A (potential_everywhere hp hb hi M ns)
  have hd := link.match_dimension hp hb hi
  refine ⟨p,A,fp.out,⟨H⟩,hbad,(Ideal.finite_factors h.exactIdeal.1).subset (fun v hv => hv.1),
    fun v hv => hv.2.1 p ns,?_⟩
  intro T hT
  have pr (v : GoodReduction.Place k) (hv : v ∈ T) := ((all v).resolve_right (hT v hv)).1
  have cy : DegreesOn P.A A T := by
    apply cyclic_on P.A A T H
    intro v _ hv
    let _ : Fact (H.ℓ v).Prime := H.prime v
    obtain ⟨J,hJ⟩ := lift_at_prime (A.prime v)
    obtain ⟨t,hk,det,comm,hf⟩ := link.principal_tate_image ll hp hw hb hi hd
      (pr v hv).2.1 (pr v hv).2.2.1 (H.away v) (A.prime v) (H.T v) J hJ
    exact quotient_on_block (F := PadicAlgCl (H.ℓ v)) J hJ (A.action v) (ho v) (A.onto v) t.toMonoidHom
      (fun g : Inertia (A.prime v) => Iff.trans (H.action v g) (hk g)) det comm hf
  refine ⟨cy,fun hE => ?_⟩
  have dv : A.MOn T ∣ 12 := by
    apply Finset.lcm_dvd
    intro v hv
    have hv' : v ∈ T := (Finset.mem_filter.mp hv).2
    let _ : Fact (H.ℓ v).Prime := H.prime v
    obtain ⟨J,hJ⟩ := lift_at_prime (A.prime v)
    obtain ⟨t,hk,det,comm,_,ht⟩ := link.principal_tate_rational ll hp hw hb hi hd
      (pr v hv').2.1 (pr v hv').2.2.1 (H.away v) (A.prime v) (H.T v) J hJ hE
    exact card_dvd_twelve_on_block (F := PadicAlgCl (H.ℓ v)) (A.action v) (A.onto v)
      (t.toMonoidHom.comp (Inertia (A.prime v)).subtype)
      (fun g : Inertia (A.prime v) => Iff.trans (H.action v g) (hk g)) det comm ht
  exact ⟨dv,cy.2.2 fun hh => (by decide : ¬ 8 ∣ 12) (hh.trans dv)⟩
end NumberFieldES
#print axioms NumberFieldES.cyclic_outside
