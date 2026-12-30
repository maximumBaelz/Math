import Global01
import ESPointCount
import LieModelB
import IntegralStageB
import ESReal02
import ESCC02
import ESCheb01

/-! Existence and splitting on every field factor, for the same matched pair.
    All correspondence inputs are explicit until the last application. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Filter Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place (IsRestriction)
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open scoped Classical

namespace NumberFieldES
variable {k : Fld} [NumberField k] {π : CF k} {P : Pair k ℂ} {d : ℕ}

/-- The statements of the correspondence, retaining the two witnesses explicitly. -/
def MatchedData (π : CF k) (P : Pair k ℂ) (d : ℕ) : Prop :=
  Belongs P π ∧
    (∀ P', Belongs P' π → P.Isogenous P') ∧
    NumberField P.E ∧ TraceField π P.E ∧ P.Index d ∧
    P.A.EndRank (d ^ 2 * Module.finrank ℚ P.E) ∧
    (d = 1 ∨ d = 2) ∧ (∀ τ : k →+* ℂ, ComplexEmbedding.IsReal τ → d = 1) ∧
    topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ) ∧
    (∀ τ, P.LieDim τ d) ∧
    (∀ v, EulerFactorsAt P π v ∧ LocalGlobalCompatibilityAt P π v) ∧
    (∀ v, ∃! a, FormExponent π v a ∧
      VarietyExponent P.A v (d * Module.finrank ℚ P.E * a)) ∧
    ∃ (family : (P.E →+* ℂ) → CF k) (Q : Place k → ℤ[X]),
      (∀ ψ, Belongs (conjugate P ψ) (family ψ) ∧ (family ψ).rk = 2) ∧
      IsEulerProduct P.A Q ∧
      ∀ v, ∃ R : P.E[X], (∀ i, IsIntegral ℤ (R.coeff i)) ∧ Realizes P v R ∧
        (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
          R.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
        (∀ ψ (s : ℂ), LocalLanglandsTheory.localLFactorInv {motivic (family ψ)} v s =
          R.eval₂ ψ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
        ((Q v).map (algebraMap ℤ ℂ) = ∏ᶠ ψ : P.E →+* ℂ, (R.map ψ) ^ d) ∧
        ∀ s : ℂ, aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v) =
          ∏ᶠ ψ : P.E →+* ℂ, R.eval₂ ψ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ d

/-- The pointed rational algebra carries the actual integral endomorphisms.
    It is unique up to unique equivalence preserving these maps. -/
def AlgebraData (P : Pair k ℂ) (d : ℕ) (D : Type) [DivisionRing D] [CharZero D]
    [Algebra P.E D] (M : Lie.RationalModel P D) : Prop :=
  Algebra.IsCentral P.E D ∧ Module.finrank P.E D = d^2 ∧ Splits P D d ∧
  ∀ (D' : Type) [DivisionRing D'] [CharZero D'] [Algebra P.E D']
    (M' : Lie.RationalModel P D'), ∃! u : D ≃ₐ[P.E] D', ∀ f, u (M.emb f) = M'.emb f

theorem realize_algebra (h : MatchedData π P d) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D)
      (M : Lie.RationalModel P D), AlgebraData P d D M := by
  obtain ⟨_, _, hE, _, idx, rank, cases, _, _, lie, _⟩ := h
  obtain ⟨D, dr, hz, alg, ⟨M⟩⟩ := Lie.exists_model (P := P) rank
  refine ⟨D,dr,hz,alg,M,M.central,M.relative_rank idx,?_,?_⟩
  · exact fun L _ _ q hq => Lie.split_factor M L q hq (by omega) idx lie
  · exact fun _ _ _ _ M' => M.unique M' rank

/-- This includes the real-place alternative, all Euler factors and every
    algebra splitting, with no reduction-theoretic assumption. -/
theorem theorem_one_algebra (corresp : Correspondence k) (forms : Forms) (ep : EveryPlace)
    (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ), MatchedData π P d ∧
      ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D)
        (M : Lie.RationalModel P D), AlgebraData P d D M := by
  obtain ⟨P,d,h⟩ := arbitrary_field corresp forms ep π hp
  have hm : MatchedData π P d := h
  exact ⟨P,d,hm,realize_algebra hm⟩

def Trivial (π : CF k) := π.f.IsCC (AutomorphicRepresentationsGL.Hecke.one k)

theorem MatchedData.real_centre (h : MatchedData π P d)
    (hp : ParallelTwo π) (homega : Trivial π) : IsTotallyReal P.E := by
  have g := Results.weights_zero_one_iff_abelian_varieties
  exact ESDeter.totally_real (g.1.2 k).toCorrespondenceFinite g.2.2.1 hp
    (ESDeter.trivialCentral_of_isCC hp.2.1 homega) h.1

/-- Only arithmetic facts about integral semistable models and the action
    on the common special fibre are requested. -/
structure GeometricInputs (P : Pair k ℂ) [NumberField P.E] (D : Type)
    [DivisionRing D] [CharZero D] [Algebra P.E D] : Prop where
  models : P.Index 2 → ∀ v, IntegralStage P v
  comparison : P.Index 2 → IsTotallyReal P.E → ∀ (ℓ : ℕ) [Fact ℓ.Prime]
      (ι : PadicAlgCl ℓ ≃+* ℂ) (t : Rep k ℓ 2) (m : ℕ),
      Constituent P.A (fun e => ι.symm (P.φ e)) m t →
      (∀ σ, (t σ).val.det = ESDeter.cyclo k ℓ σ) →
      ∀ v : Place k, (ℓ : 𝓞 k) ∉ v.asIdeal → PotentiallyGoodAt P.A v →
      ∀ R, IsRestriction t.toMonoidHom v R →
        Specialization P.E (PadicAlgCl ℓ) D _ R (Ideal.absNorm v.asIdeal)

theorem GeometricInputs.reduction [NumberField P.E] {D : Type}
    [DivisionRing D] [CharZero D] [Algebra P.E D] (geo : GeometricInputs P D)
    (M : Lie.RationalModel P D) (real : IsTotallyReal P.E) : ReductionInput P D :=
  ⟨fun idx v => (geo.models idx v).toSemistable M idx, fun idx => geo.comparison idx real⟩

end NumberFieldES

#print axioms NumberFieldES.realize_algebra
#print axioms NumberFieldES.theorem_one_algebra
#print axioms NumberFieldES.MatchedData.real_centre
#print axioms NumberFieldES.GeometricInputs.reduction
