import ESCompanion
import ESDetect
import ESPadicTransfer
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

theorem all_degrees {p : ℕ} [Fact p.Prime] (above : (p : 𝓞 k) ∈ v.asIdeal) :
    DegreeLift v p := by
  intro R e K ρ read g hg f _ hf
  exact Ramification.padic_lift (x := lf v) above read hg hf

/-- Just one finite completion where the algebra does not split suffices.
It can be over the residue characteristic of the place under study. -/
theorem at_one_prime {p : ℕ} [Fact p.Prime] (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : Lie.RationalModel P D) (ram : RamifiedAt P D p)
    (per : ∀ {a ε r ψ}, IsLocalLanglandsData a ε r → Linked ε r P π ψ → DetRule ψ v) :
    PotentiallyGoodAt P.A v :=
  good_by_det hp hb hi M ram all_degrees per

theorem all_potential {p : ℕ} [Fact p.Prime] (hp : ParallelTwo π) (hw : Trivial π)
    (hb : Belongs P π) (hi : P.Index 2) (M : Lie.RationalModel P D) (ram : RamifiedAt P D p)
    (v : Place k) : PotentiallyGoodAt P.A v :=
  at_one_prime hp hb hi M ram (fun ll link => det_rule link ll hp hw hb v)

/-- At index two, a single nonsplit finite completion and inertia tests
only on the prime divisors of the automorphic conductor suffice. -/
theorem one_prime_local [NumberField P.E] (hp : ParallelTwo π) (hw : Trivial π)
    (h : ArithmeticData π P d I) (M : Lie.RationalModel P D)
    (ns : d = 2 → ∃ (p : ℕ) (_ : Fact p.Prime), RamifiedAt P D p)
    (test : d = 2 → ∀ v : Place k, v.asIdeal ∣ I → ImageEvidence π P D v) :
    LocalData π P d I ∧ BadData π P d I := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  apply from_bad_places hp h ll link
  intro h2 v hv
  subst d
  obtain ⟨p,fp,ram⟩ := ns rfl
  have hg := all_potential hp hw h.matched.1 h.matched.2.2.2.2.1 M ram v
  exact ⟨hg,fun _ => (test rfl v hv).conclusion hp h M ll link hw hv hg⟩

/-- A nonzero monodromy operator excludes a nonsplit algebra at every
finite completion, including completions in the same characteristic. -/
theorem no_finite_obstruction (hp : ParallelTwo π) (hw : Trivial π)
    (h : ArithmeticData π P 2 I) (M : Lie.RationalModel P D)
    (link : Linked ε r P π ψ) (hn : (ψ.fin v).N ≠ 0) (p : ℕ) [Fact p.Prime] :
    ¬ RamifiedAt P D p :=
  fun ram => hn ((link.reduction v).2.mp
    (all_potential hp hw h.matched.1 h.matched.2.2.2.2.1 M ram v))

end NumberFieldES
#print axioms NumberFieldES.all_potential
#print axioms NumberFieldES.one_prime_local
#print axioms NumberFieldES.no_finite_obstruction
