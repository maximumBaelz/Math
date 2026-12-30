import ESQuotientBlock
import ESTateRational
import ESInertiaRationalOrder
import GWFinal
import ESNonsplitAllB
import ESPolarReduction

/-!
# Principal local parameters and a single global field of good reduction

The inertia groups here are quotients obtained directly from a full
Tate module. No previously selected geometric fibre is required.
-/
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

def CyclicDegrees {K : Type} [Field K] [NumberField K] (B : AbelianVariety K) (A : InertiaData.{0,0} K) : Prop :=
    (∀ n ∈ GoodDegrees (GoodOver B), A.M₀ ∣ n) ∧
    (∃ L : GoodReduction.Extension K, CyclicField L ∧ GoodOver B L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀))) ∧
    (¬ 8 ∣ A.M₀ → IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : GoodReduction.Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀)

def CyclicConclusion {K : Type} [Field K] [NumberField K] (B : AbelianVariety K) : Prop :=
    ∃ A : InertiaData.{0,0} K, Nonempty (TateImages B A) ∧
      (∀ v, v ∈ A.bad ↔ ¬ GoodReductionAt B v) ∧ A.LocalInput ∧ CyclicDegrees B A

theorem cyclic_parameters [NumberField P.E]
    (hp : ParallelTwo π) (hw : Trivial π) (hb : Belongs P π) (hi : P.Index d)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (pr : ∀ v, PrincipalAt P r ψ v) : CyclicConclusion P.A := by
  obtain ⟨A,⟨H⟩,ho,hbad,_⟩ := tate_images_full (K := ↥k) P.A (fun v => (pr v).1)
  have hd := link.match_dimension hp hb hi
  have loc : A.LocalInput := by
    intro v _
    let _ : Fact (H.ℓ v).Prime := H.prime v
    obtain ⟨J,hJ⟩ := lift_at_prime (A.prime v)
    obtain ⟨t,hk,det,comm,hf⟩ := link.principal_tate_image ll hp hw hb hi hd
      (pr v).2.1 (pr v).2.2.1 (H.away v) (A.prime v) (H.T v) J hJ
    exact quotient_on_block (F := PadicAlgCl (H.ℓ v)) J hJ (A.action v) (ho v) (A.onto v) t.toMonoidHom
      (fun g : Inertia (A.prime v) => Iff.trans (H.action v g) (hk g)) det comm hf
  exact ⟨A,⟨H⟩,hbad,loc,A.corollary5 (Wang.extension k) loc
    (geometric_criterion (K := ↥k) P.A A H (all_base_changes P.A))⟩

def RationalCyclicConclusion {K : Type} [Field K] [NumberField K] (B : AbelianVariety K) : Prop :=
    ∃ A : InertiaData.{0,0} K, Nonempty (TateImages B A) ∧
      (∀ v, v ∈ A.bad ↔ ¬ GoodReductionAt B v) ∧ A.LocalInput ∧ CyclicDegrees B A ∧
      (∀ v, A.order v = 1 ∨ A.order v = 2 ∨ A.order v = 3 ∨ A.order v = 4 ∨ A.order v = 6) ∧
      A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : GoodReduction.Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀

theorem cyclic_rational_parameters [NumberField P.E]
    (hp : ParallelTwo π) (hw : Trivial π) (hb : Belongs P π) (hi : P.Index d)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (pr : ∀ v, PrincipalAt P r ψ v) (hE : finrank ℚ P.E = 1) :
    RationalCyclicConclusion P.A := by
  obtain ⟨A,⟨H⟩,hbad,loc,cy⟩ := cyclic_parameters hp hw hb hi ll link pr
  have hd := link.match_dimension hp hb hi
  have ord (v : GoodReduction.Place k) :
      A.order v = 1 ∨ A.order v = 2 ∨ A.order v = 3 ∨ A.order v = 4 ∨ A.order v = 6 := by
    let _ : Fact (H.ℓ v).Prime := H.prime v
    obtain ⟨J,hJ⟩ := lift_at_prime (A.prime v)
    obtain ⟨t,hk,det,comm,_,ht⟩ := link.principal_tate_rational ll hp hw hb hi hd
      (pr v).2.1 (pr v).2.2.1 (H.away v) (A.prime v) (H.T v) J hJ hE
    exact rational_orders_on_block (F := PadicAlgCl (H.ℓ v)) (A.action v) (A.onto v) (t.toMonoidHom.comp (Inertia (A.prime v)).subtype)
      (fun g : Inertia (A.prime v) => Iff.trans (H.action v g) (hk g)) det comm ht
  have dv : A.M₀ ∣ 12 := by
    apply Finset.lcm_dvd
    intro v _
    rcases ord v with e|e|e|e|e <;> rw [e] <;> decide
  have h8 : ¬ 8 ∣ A.M₀ := fun h => (by decide : ¬ 8 ∣ 12) (h.trans dv)
  exact ⟨A,⟨H⟩,hbad,loc,cy,ord,dv,cy.2.2 h8⟩

theorem rational_from_local (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (hl : LocalData π P d I) (hw : Trivial π) (h2 : d = 2) (hE : finrank ℚ P.E = 1) :
    RationalCyclicConclusion P.A := by
  let _ : NumberField P.E := h.matched.2.2.1
  obtain ⟨a,ε,r,ll,ψ,link,_,_,pr,_⟩ := hl
  exact cyclic_rational_parameters hp hw h.matched.1 h.matched.2.2.2.2.1 ll link
    (fun v => (pr hw h2 v).1) hE

theorem cyclic_from_local (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (hl : LocalData π P d I) (hw : Trivial π) (h2 : d = 2) : CyclicConclusion P.A := by
  let _ : NumberField P.E := h.matched.2.2.1
  obtain ⟨a,ε,r,ll,ψ,link,_,_,pr,_⟩ := hl
  exact cyclic_parameters hp hw h.matched.1 h.matched.2.2.2.2.1 ll link
    (fun v => (pr hw h2 v).1)

theorem two_characteristics (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (ram : d = 2 → TateAction.TwoCharacteristics P D) :
    LocalData π P d I ∧ BadData π P d I ∧ (Trivial π → d = 2 → CyclicConclusion P.A) := by
  let _ : NumberField P.E := h.matched.2.2.1
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  suffices s : LocalData π P d I ∧ BadData π P d I from ⟨s.1,s.2,cyclic_from_local hp h s.1⟩
  apply from_bad_places hp h ll link
  rintro rfl v _
  exact ⟨(NonsplitAway.of_two (ram rfl) v).good hp h.matched.1 h.matched.2.2.2.2.1 M,
    fun hw => TateAction.by_two_characteristics hp h M ll link hw (ram rfl) v⟩
end NumberFieldES
#print axioms NumberFieldES.rational_from_local
#print axioms NumberFieldES.cyclic_parameters
#print axioms NumberFieldES.cyclic_from_local
#print axioms NumberFieldES.two_characteristics
