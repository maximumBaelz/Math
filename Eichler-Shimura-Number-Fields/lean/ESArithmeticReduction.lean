import ESResidualCriteria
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






/-- All conclusions in one statement, with a single automorphic
parameter, abelian variety, coefficient field and conductor.
The two inputs are general theorems of gln outside Challenge. -/
theorem arithmetic_and_reduction (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (π : CF k) (hp : ParallelTwo π) :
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
      (d = 2 → ∀ v, PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0) ∧
      ((∃ v, (ψ.fin v).N ≠ 0) → d = 1) ∧
      BadData π P d I ∧
      (Trivial π → d = 2 → FiniteRamification P D) ∧
      (Trivial π → d = 2 → ∃ p : ℕ, p.Prime ∧ ∀ v : Place k,
        (PrincipalAt P r ψ v ∧ Even (orderAt I v)) ∨
          ((p : 𝓞 k) ∈ v.asIdeal ∧ ResidualPlace π P D I v)) ∧
      (Trivial π → d = 2 → ∃ p : ℕ, p.Prime ∧ ∀ v : Place k, ¬ Even (orderAt I v) →
        (p : 𝓞 k) ∈ v.asIdeal ∧ p - 1 ∣ 2 * finrank ℚ P.E ∧ ResidualPlace π P D I v) ∧
      (Trivial π → ∀ u v : Place k, ¬ Even (orderAt I u) → ¬ Even (orderAt I v) →
        (∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ u.asIdeal → (p : 𝓞 k) ∉ v.asIdeal) → d = 1) ∧
      ((d = 2 → TwoCharacteristics P D) → Consequences π P d I) ∧
      ((Trivial π → d = 2 → ∀ v, ¬ ResidualPlace π P D I v) → Consequences π P d I) ∧
      (ComparisonAtResidual π P d D I → Consequences π P d I) := by
  obtain ⟨P,d,I,nf,D,dr,hz,alg,M,a,ε,r,ψ,H,ha,ll,link,b,supp,hd,det,_⟩ := number_fields π hp
  have h := H.arithmetic
  obtain ⟨good,one⟩ := monodromy_alternative law st hp h M ha link
  have fin (hw : Trivial π) (h2 : d = 2) : FiniteRamification P D := by
    subst d
    exact ramification_of_trivial law st hp h M ha hw
  have comp := residual_comparison law st hp h M ha
  refine ⟨P,d,I,nf,D,dr,hz,alg,M,a,ε,r,ψ,H,ha,ll,link,b,supp,hd,det,
    good,one,bad_without_comparison law st hp h M ha,fin,?_,?_,
    index_one_of_two_odd law st hp h M ha,fun two => comp (no_residual_of_two two),
    fun none => comp (fun hw h2 v hv => (none hw h2 v hv).elim),comp⟩
  · rintro hw rfl
    exact single_characteristic hp h M ll link hw (fin hw rfl)
  · rintro hw rfl
    exact odd_exponents law st hp h M ha hw
end NumberFieldES
#print axioms NumberFieldES.arithmetic_and_reduction
