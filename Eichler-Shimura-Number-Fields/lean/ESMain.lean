import ESGlobalA
import ESConductorIdeal
import ESParity02
import ESPotentialTate
import ESRestriction

/-!
# The global statement and its finite-place refinements

The arithmetic theorem does not require specialization or semistable reduction.
The second uses only integral cocharacters for the monodromy criterion.
The third additionally uses specialization for the trivial-character cases.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open NumberField Module
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (Rec IsLocalLanglandsData)
open scoped Classical
namespace NumberFieldES
open Conductor Upstream
variable {k : Fld} [NumberField k] {π : CF k} {P : Pair k ℂ} {d : ℕ} {I : Ideal (𝓞 k)}

/-- One pair and one index across the centre, splitting, all Euler factors,
    real-place criterion and the equality of conductor ideals. -/
structure ArithmeticData (π : CF k) (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) : Prop where
  matched : MatchedData π P d
  exactIdeal : ExactIdeal π I
  uniqueIdeal : ∀ J, ExactIdeal π J → J = I
  variety : VarietyIdeal P.A (I ^ (d * finrank ℚ P.E))
  uniqueVariety : ∀ J, VarietyIdeal P.A J → J = I ^ (d * finrank ℚ P.E)
  realCentre : Trivial π → IsTotallyReal P.E

theorem arithmetic (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)), ArithmeticData π P d I ∧
      ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D)
        (M : Lie.RationalModel P D), AlgebraData P d D M := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨P,d,m,alg⟩ := theorem_one_algebra (h.1.2 k) h.2.2.1 h.2.2.2.1 π hp
  obtain ⟨I,hI,uniq⟩ := exact_from_gln π hp.2.1
  refine ⟨P,d,I,⟨m,hI,uniq,?_,?_,m.real_centre hp⟩,alg⟩
  · obtain ⟨_,_,_,_,idx,_,_,_,_,_,loc,_⟩ := m
    exact hI.variety_power idx (fun v => (loc v).2)
  · obtain ⟨_,_,_,_,idx,_,_,_,_,_,loc,_⟩ := m
    exact fun J hJ => hI.variety_eq_power (h.2.2.2.1 k).1 idx (fun v => (loc v).2) hJ

variable [NumberField P.E] {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

omit [NumberField P.E] in
theorem monodromy (hp : ParallelTwo π) (h : MatchedData π P d) (M : Lie.RationalModel P D)
    (models : P.Index 2 → ∀ v, IntegralStage P v) :
    ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2, Linked ε r P π ψ ∧
      HasLocalTest P r ψ ∧
      (d = 2 → ∀ v, PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0) ∧
      ((∃ v, (ψ.fin v).N ≠ 0) → d = 1) := by
  obtain ⟨hP,_,_,_,idx,_,cases,_,hdim,_⟩ := h
  obtain ⟨a,ε,r,ll,ψ,link,test⟩ := local_test_from_gln hp hP
  have good (h2 : d = 2) (v : Place k) : PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0 := by
    subst d
    have hg := potentially_good M idx hdim ((models idx v).toSemistable M idx)
    exact ⟨hg,(link.reduction v).2.mp hg⟩
  refine ⟨a,ε,r,ll,ψ,link,test,good,?_⟩
  rintro ⟨v,hn⟩
  exact cases.resolve_right fun h2 => hn (good h2 v).2

omit [NumberField P.E] in
theorem torsion_all (P : Pair k ℂ) : TorsionInertia P := by
  intro ℓ _ ι m t ht v away good c
  have hm : (ptV k v).P.IsMaximal := (ptV k v).max
  have ho : (ptV k v).P.LiesOver v.asIdeal := ⟨(ptV k v).ov.symm⟩
  exact Potential.constituent_inertia away good ht c (ptV k v).P

def LocalData (π : CF k) (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) : Prop :=
  ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2, Linked ε r P π ψ ∧
    (d = 2 → ∀ v, PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0) ∧
    ((∃ v, (ψ.fin v).N ≠ 0) → d = 1) ∧
    (Trivial π → d = 2 → ∀ v, PrincipalAt P r ψ v ∧ Even (orderAt I v)) ∧
    (Trivial π → (∃ v t, (ψ.fin v).IsEssentiallyDiscreteParameter t) → d = 1) ∧
    (Trivial π → d = 2 → IsSquare I) ∧
    (Trivial π → ¬ IsSquare I → d = 1)

theorem finite_places (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (geo : GeometricInputs P D) : LocalData π P d I := by
  obtain ⟨a,ε,r,ll,ψ,link,test,good,nzero⟩ := monodromy hp h.matched M geo.models
  obtain ⟨hP,_,_,_,idx,_,cases,_,hdim,_⟩ := h.matched
  have loc (homega : Trivial π) (h2 : d = 2) (v : Place k) :
      PrincipalAt P r ψ v ∧ Even (orderAt I v) := by
    subst d
    have hω := ESDeter.trivialCentral_of_isCC hp.2.1 homega
    have red := geo.reduction M (h.realCentre homega)
    exact ⟨principal_of_reduction M red ESDeter.finite_chebotarev hp hω hP idx hdim test v,
      even_at M red ESDeter.finite_chebotarev (lift_all k) (torsion_all P) hp hω hP idx hdim
        (h.exactIdeal.2 v)⟩
  have sq (homega : Trivial π) (h2 : d = 2) : IsSquare I :=
    (square_iff_even h.exactIdeal.1).mpr fun v => (loc homega h2 v).2
  refine ⟨a, ε, r, ll, ψ, link, good, nzero, loc, ?_, sq, ?_⟩
  · rintro homega ⟨v,t,hd⟩
    exact cases.resolve_right fun h2 => (loc homega h2 v).1.2.2.2.2 t hd
  · exact fun homega hn => cases.resolve_right fun h2 => hn (sq homega h2)

/-- Uniform form of the two remaining geometric inputs, only at index two.
    The chosen rational endomorphism algebra is constructed in the proof. -/
def GeometryFor (π : CF k) : Prop :=
  ∀ (P : Pair k ℂ) [NumberField P.E], Belongs P π → P.Index 2 →
  ∀ (D : Type) [DivisionRing D] [CharZero D] [Algebra P.E D],
    Lie.RationalModel P D → GeometricInputs P D

theorem theorem_one (π : CF k) (hp : ParallelTwo π) (geometry : GeometryFor π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)), ArithmeticData π P d I ∧
      LocalData π P d I ∧ ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D)
        (_ : Algebra P.E D) (M : Lie.RationalModel P D), AlgebraData P d D M := by
  obtain ⟨P,d,I,h,D,dr,hz,alg,M,ha⟩ := arithmetic π hp
  let _ : NumberField P.E := h.matched.2.2.1
  refine ⟨P,d,I,h,finite_places hp h M ?_,D,dr,hz,alg,M,ha⟩
  exact ⟨fun idx => (geometry P h.matched.1 idx D M).models idx,
    fun idx => (geometry P h.matched.1 idx D M).comparison idx⟩

end NumberFieldES
#print axioms NumberFieldES.arithmetic
#print axioms NumberFieldES.monodromy
#print axioms NumberFieldES.torsion_all
#print axioms NumberFieldES.finite_places
#print axioms NumberFieldES.theorem_one
