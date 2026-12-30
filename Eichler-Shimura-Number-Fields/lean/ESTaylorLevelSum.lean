import ESTaylorByPeriods
import ESCuspLevelTrace

/-!
# Taylor's theorem from the global U₁ right-coset trace

We use the global level orbit on ordinary cocycles. The compatibility
with the local branches at every cusp is proved by changing representatives
and reducing the global trace to a fixed system of local lifts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open scoped Classical InnerProductSpace
namespace NumberFieldES.Taylor
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}
variable {Z D A B Z₁ Z₀ V : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  [CompleteSpace Z] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup Z₁] [Module ℂ Z₁] [AddCommGroup Z₀] [Module ℂ Z₀]
  [AddCommGroup V] [Module ℂ V] {U : B → Subgroup (𝓞 k)ˣ}
  [∀ b, (U b).FiniteIndex] {T : Ends.ComplexMap U Z₁ Z₀}
  {S : Module.End ℂ Z₁} {θ : Operators N → ℂ}


open CategoryTheory AlgebraicGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open MainClauses.ArithmeticGeometry
open NumberField Module Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems


theorem taylor_from_level_sum (hw : RayGenerator p w)
    (P : PeriodTests N Z D)
    (E : Ends.Coordinates T p V)
    (hi : ∀ z x, ∀ u ∈ U₁ N, E.view z (Ends.rightWindow x u) = E.view z x)
    (hsum : ∀ z x, E.view (S z) x =
      ∑ᶠ q ∈ hw.levelOrbit, E.view z (Ends.rightWindow x q.out))
    (R : T.Realization P.forms.comparison)
    (hs : ∀ z, R.ordinary (T.classes (S z)) =
      (P.transpose (.inl p)).dualMap (R.ordinary (T.classes z)))
    (M : CoefficientModel P.forms A) {x : Module.Dual ℂ D} (hx : x ≠ 0)
    (he : ∀ i, (P.transpose i).dualMap x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ ∧
      ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) (Q : Place k → ℤ[X]),
      ArithmeticData σ P d I ∧ P.E = heckeField θ ∧ I ∣ N ∧ IsEulerProduct P.A Q ∧
      (∀ v : Good N, (σ.f.loc v.val).Sph ∧
        TaylorFactor P σ d (Q v.val) v.val ∧ NormCount P d θ Q v) ∧
      ∃ (D' : Type) (_ : DivisionRing D') (_ : CharZero D') (_ : Algebra P.E D')
        (M : Lie.RationalModel P D'), AlgebraData P d D' M ∧ PowerData P D' d ∧
          ∃ Y : AbelianVariety k, Nonempty (Lie.Power P Y (2/d)) ∧
            topologicalKrullDim Y.X.left = (2 * finrank ℚ P.E : ℕ) ∧
            Nonempty (Lie.RationalEnd Y (Matrix (Fin (2/d)) (Fin (2/d)) D')) ∧
            Lie.PowerModels P Y (2/d) ∧ Lie.PlainModels P Y (2/d) ∧
            ExactCount P d θ Q Y ∧
            ∀ v : Good N, GoodReductionAt P.A v.val ∧ GoodReductionAt Y v.val ∧
              ModelCount P d θ Q Y v := by
  have hc : Ends.Convolution E w S := Ends.convolution_of_level_sum E hw hi hsum
  exact taylor_from_periods hw P E hc R hs M hx he hn

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.taylor_from_level_sum

