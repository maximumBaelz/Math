import ESHasseGln
import RosatiTypeCheck01
import ESCyclicComplement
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

open Hasse.GlnCheck (IsNormAt)

theorem arithmetic_from_both_statements
    (hnorm : ∀ {F K : Type} [Field F] [NumberField F]
      [Field K] [NumberField K] [Algebra F K] [IsGalois F K] {b : F}
      [IsCyclic Gal(K/F)] (_ : ∀ v, IsNormAt K v b)
      (_ : ∀ φ : F →+* ℝ, ∃ x, x ^ finrank F K = φ b), ∃ x : K, Algebra.norm F x = b)
    (hrosati : AbelianMotives.ClassicalResults₂.StRosati)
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
      (ComparisonAtResidual π P d D I → Consequences π P d I) :=
  arithmetic_and_reduction (Hasse.GlnCheck.from_statement @hnorm) (Definite.rosati_transfer hrosati) π hp

#print axioms NumberFieldES.arithmetic_from_both_statements
end NumberFieldES
