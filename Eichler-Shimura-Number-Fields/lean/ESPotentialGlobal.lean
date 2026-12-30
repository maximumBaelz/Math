import ESPolarReduction
import ESNoHamiltonB
import ESHasseFinite
import ESDefinite
import ESFiniteStructure
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical
open scoped TensorProduct
open Module
namespace NumberFieldES
open Upstream Conductor
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

variable {d : ℕ} {I : Ideal (𝓞 k)} {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]


open TateAction



/-- Potential good reduction of a matched index-two variety. No
local model, finite ramification or preselected polarization is input. -/
theorem potential_from_gln_clauses (law : Hasse.CyclicNormLaw)
    (st : Definite.RosatiStatement) (hp : ParallelTwo π)
    (h : ArithmeticData π P 2 I) (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M)
    (v : Place k) : PotentiallyGoodAt P.A v := by
  let _ : NumberField P.E := h.matched.2.2.1
  have hb := h.matched.1
  have hi := h.matched.2.2.2.2.1
  rcases ramified_or_hamilton law M ha with ⟨p,fp,ram⟩ | ⟨q,_⟩
  · exact potential_everywhere hp hb hi M ram v
  · obtain ⟨ℓ,hℓ,away⟩ := prime_away v
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    exact Definite.potential_of_hamilton_from_rosati st M hp hb hi away q

theorem monodromy_alternative (law : Hasse.CyclicNormLaw)
    (st : Definite.RosatiStatement) (hp : ParallelTwo π)
    (h : ArithmeticData π P d I) (M : Lie.RationalModel P D) (ha : AlgebraData P d D M)
    (link : Linked ε r P π ψ) :
    (d = 2 → ∀ v, PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0) ∧
    ((∃ v, (ψ.fin v).N ≠ 0) → d = 1) := by
  have good (h2 : d = 2) (v : Place k) : PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0 := by
    subst d
    have hg := potential_from_gln_clauses law st hp h M ha v
    exact ⟨hg,(link.reduction v).2.mp hg⟩
  refine ⟨good,?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨_,_,_,_,_,_,cases,_⟩ := h.matched
  exact cases.resolve_right fun h2 => hv (good h2 v).2

end NumberFieldES
#print axioms NumberFieldES.potential_from_gln_clauses
#print axioms NumberFieldES.monodromy_alternative
