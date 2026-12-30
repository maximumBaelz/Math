import ESFiniteRam
import ESAllDet
set_option autoImplicit false
set_option maxHeartbeats 3500000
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


/-- The completion can be over any rational prime. The deduction works
without imposing a condition on the central character. -/
theorem potential_everywhere {p : ℕ} [Fact p.Prime] (hp : ParallelTwo π)
    (hb : Belongs P π) (hi : P.Index 2) (M : Lie.RationalModel P D)
    (ram : RamifiedAt P D p) (v : Place k) :
    PotentiallyGoodAt P.A v :=
  at_one_prime hp hb hi M ram (fun ll link => det_rule_parallel link ll hp hb v)

def FiniteRamification (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D] : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime), RamifiedAt P D p

/-- The only further local input in the trivial-central-character case
is the image test at the bad places. -/
theorem from_ramification [NumberField P.E] (hp : ParallelTwo π)
    (h : ArithmeticData π P d I) (M : Lie.RationalModel P D)
    (ns : d = 2 → FiniteRamification P D)
    (test : Trivial π → d = 2 → ∀ v : Place k, v.asIdeal ∣ I → ImageEvidence π P D v) :
    LocalData π P d I ∧ BadData π P d I := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  apply from_bad_places hp h ll link
  intro h2 v hv
  subst d
  obtain ⟨p,fp,ram⟩ := ns rfl
  have hg := potential_everywhere hp h.matched.1 h.matched.2.2.2.2.1 M ram v
  exact ⟨hg,fun hw => (test hw rfl v hv).conclusion hp h M ll link hw hv hg⟩

/-- All tests refer to one system. The ramification and image conditions
enter the final implications only. -/
theorem number_fields (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) (_ : NumberField P.E)
      (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D)
      (M : Lie.RationalModel P D) (a : ArtinMapFamily) (ε : EpsilonFactorFunction)
      (r : Rec) (ψ : Fam k 2),
      ExactResult π P d I ∧ AlgebraData P d D M ∧ IsLocalLanglandsData a ε r ∧
      Linked ε r P π ψ ∧ LocalBounds π P d I D r ψ ∧
      {v : Place k | v.asIdeal ∣ I}.Finite ∧
      (∀ (L : Type) [Field L] [Algebra P.E L] [FiniteDimensional P.E L],
        (k →+* L) → d ∣ finrank P.E L) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ (v : Place k) (u : (lf v).W), deg u = -1 →
        ((ψ.fin v).ρ u).det ^ m = (Ideal.absNorm v.asIdeal : ℂ) ^ m) ∧
      (d = 2 → FiniteRamification P D →
        ∀ v, PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0) ∧
      (((d = 2 → FiniteRamification P D) ∧
         (Trivial π → d = 2 → ∀ v : Place k, v.asIdeal ∣ I → ImageEvidence π P D v)) →
          LocalData π P d I ∧ BadData π P d I) ∧
      ((d = 2 → ∀ v : Place k, v.asIdeal ∣ I → LocalEvidence π P D v) →
        LocalData π P d I ∧ BadData π P d I) ∧
      (Trivial π → (d = 2 → ∀ v : Place k, v.asIdeal ∣ I → TraceTest π P v) →
        LocalData π P d I ∧ BadData π P d I ∧
        (d = 2 → ∀ v : Place k, v.asIdeal ∣ I → orderAt I v = 2)) := by
  obtain ⟨P,d,I,nf,D,dr,hz,alg,M,a,ε,r,ψ,h,ha,ll,link,hb,supp,hd,rest⟩ := companion π hp
  have hP := h.arithmetic.matched.1
  refine ⟨P,d,I,nf,D,dr,hz,alg,M,a,ε,r,ψ,h,ha,ll,link,hb,supp,hd,
    det_rule_uniform link ll hp hP,?_,fun inputs =>
      from_ramification hp h.arithmetic M inputs.1 inputs.2,rest⟩
  rintro rfl ⟨p,fp,ram⟩ v
  have hg := potential_everywhere hp hP h.arithmetic.matched.2.2.2.2.1 M ram v
  exact ⟨hg,(link.reduction v).2.mp hg⟩
end NumberFieldES
#print axioms NumberFieldES.potential_everywhere
#print axioms NumberFieldES.from_ramification
#print axioms NumberFieldES.number_fields
