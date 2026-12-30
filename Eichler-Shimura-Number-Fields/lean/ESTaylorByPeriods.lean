import ESTaylorCharts
import ESCountClosed
/-!
# Compact period tests and spherical adjoints

Only the periods against compact complementary classes enter the proof.
Their common kernel need not equal the space of coboundaries. Its orthogonal
complement is contained in the orthogonal complement of every space of
coboundaries on which the periods vanish. Change of variables and the two
inner-product identities yield stability of the kernel and its orthogonal
complement, without hypotheses on any space of exact forms.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open scoped Classical InnerProductSpace
namespace NumberFieldES.Taylor
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

structure PeriodTests (N : Ideal (𝓞 k)) (Z D : Type) [NormedAddCommGroup Z]
    [InnerProductSpace ℂ Z] [CompleteSpace Z] [AddCommGroup D] [Module ℂ D] where
  small : Submodule ℂ Z
  integral : D →ₗ[ℂ] (Z →L[ℂ] ℂ)
  hecke : Operators N → Z →L[ℂ] Z
  transpose : Operators N → Module.End ℂ D
  support : ∀ i z, z ∈ small → hecke i z ∈ small
  change_vars : ∀ i d z, integral d (hecke i z) = integral (transpose i d) z
  onto : ∀ v : Good N, Function.Surjective (transpose (.inr v))
  isometry : ∀ (v : Good N) x y, ⟪hecke (.inr v) x, hecke (.inr v) y⟫_ℂ = ⟪x,y⟫_ℂ
  surjective : ∀ v : Good N, Function.Surjective (hecke (.inr v))
  duality : ∀ (v : Good N) x y, ⟪hecke (.inl v) x, hecke (.inr v) y⟫_ℂ = ⟪x, hecke (.inl v) y⟫_ℂ

namespace PeriodTests
omit [NumberField ↥k]
variable {Z D : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [AddCommGroup D] [Module ℂ D] (P : PeriodTests N Z D)

theorem central (v : Good N) (x : Z) :
    P.hecke (.inr v) (ContinuousLinearMap.adjoint (P.hecke (.inr v)) x) = x := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨y,rfl⟩ := P.surjective v y
  rw [P.isometry,ContinuousLinearMap.adjoint_inner_left]

theorem prime (v : Good N) (x : Z) :
    P.hecke (.inr v) (ContinuousLinearMap.adjoint (P.hecke (.inl v)) x) = P.hecke (.inl v) x := by
  apply ext_inner_right ℂ
  intro y
  obtain ⟨y,rfl⟩ := P.surjective v y
  rw [P.isometry,ContinuousLinearMap.adjoint_inner_left,P.duality]

def invisible : Submodule ℂ Z := ⨅ d, LinearMap.ker (P.integral d).toLinearMap

theorem invisible_iff (z : Z) : z ∈ P.invisible ↔ ∀ d, P.integral d z = 0 := by
  rw [invisible,Submodule.mem_iInf]
  exact Iff.rfl

theorem stable (i : Operators N) (z : Z) (hz : z ∈ P.invisible) : P.hecke i z ∈ P.invisible := by
  rw [P.invisible_iff] at hz ⊢
  intro d
  rw [P.change_vars,hz]

theorem adj (i : Operators N) (z : Z) (hz : z ∈ P.invisible) :
    ContinuousLinearMap.adjoint (P.hecke i) z ∈ P.invisible := by
  have cancel (v : Good N) (u : Z) (h : P.hecke (.inr v) u ∈ P.invisible) : u ∈ P.invisible := by
    rw [P.invisible_iff] at h ⊢
    intro d
    obtain ⟨d,rfl⟩ := P.onto v d
    rw [← P.change_vars]
    exact h d
  rcases i with v | v
  · apply cancel v
    rw [P.prime]
    exact P.stable _ _ hz
  · apply cancel v
    rw [P.central]
    exact hz

def forms : ClosedForms (Operators N) Z D where
  cob := P.invisible
  small := P.small
  integral := P.integral
  stokes d z hz := (P.invisible_iff z).mp hz d
  hecke := P.hecke
  transpose := P.transpose
  exact_map := P.stable
  adjoint_map := P.adj
  support := P.support
  change_vars := P.change_vars

theorem relations : P.forms.StarRelations := ⟨P.onto,P.central,P.prime⟩

theorem least_is_harmonic (B : Submodule ℂ Z) (stokes : ∀ d, ∀ z ∈ B, P.integral d z = 0) :
    P.forms.cobᗮ ≤ Bᗮ :=
  Submodule.orthogonal_le (show B ≤ P.invisible from
    fun z hz => (P.invisible_iff z).mpr (fun d => stokes d z hz))

end PeriodTests

open RamanujanSelberg (G hecke)
variable {Z D A B Z₁ Z₀ V : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  [CompleteSpace Z] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup Z₁] [Module ℂ Z₁] [AddCommGroup Z₀] [Module ℂ Z₀]
  [AddCommGroup V] [Module ℂ V] {U : B → Subgroup (𝓞 k)ˣ}
  [∀ b, (U b).FiniteIndex] {T : Ends.ComplexMap U Z₁ Z₀}
  {S : Module.End ℂ Z₁} {θ : Operators N → ℂ}

/-- Taylor's criterion from cochain and harmonic coefficient comparisons.
The source consists of ordinary cocycles and the end charts. There is no
assumption of a compact lift, cohomological Hecke spectrum, or local
conductor bound on any automorphic representation. -/
theorem cusp_from_periods (hw : RayGenerator p w)
    (P : PeriodTests N Z D)
    (E : Ends.Coordinates T p V) (hc : Ends.Convolution E w S)
    (R : T.Realization P.forms.comparison)
    (hs : ∀ z, R.ordinary (T.classes (S z)) =
      (P.transpose (.inl p)).dualMap (R.ordinary (T.classes z)))
    (M : CoefficientModel P.forms A) {x : Module.Dual ℂ D} (hx : x ≠ 0)
    (he : ∀ i, (P.transpose i).dualMap x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ := by
  exact cusp_from_charts hw P.forms P.relations E hc R hs M hx he hn

open CategoryTheory AlgebraicGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open MainClauses.ArithmeticGeometry
open NumberField Module Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems

/-- The arithmetic part takes the *same* representation and match, including
control of all its local exponents. This part is independent of the model
for ordinary cohomology. -/
theorem Matches.geometric_data {σ : CF k} (hσ : Matches N θ σ) (h₀ : N ≠ 0) :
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
  have dict : MainClauses.ArithmeticGeometry.Dict.OverField k :=
    Results.words.2.2.2.2.2.2.2.2.1.2 k
  have ep := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1
  obtain ⟨P,d,I,h,D',dr,hz,alg,M,ha⟩ := arithmetic σ hσ.1
  obtain ⟨hE,J',Q,hI,hN,_,hQ,hev⟩ := hσ.arithmetic_data dict ep h₀ h.matched
  have e := h.uniqueIdeal J' hI
  subst J'
  obtain ⟨Y,⟨W⟩,hY,m,plain,hg⟩ :=
    actual_power_full h.matched (fun v : Good N => ⟨(hev v).1, (hev v).2.2⟩)
  exact ⟨P,d,I,Q,h,hE,hN,hQ,hev,D',dr,hz,alg,M,ha,powers h.matched M,
    Y,⟨W⟩,hY,⟨W.model M h.matched.2.2.2.2.2.1⟩,m,plain,
    close_count (trace_count h.matched hQ plain
      (fun v : Good N => ⟨(hev v).1, (hev v).2.2⟩)),hg⟩

/-- Taylor's ordinary-cohomology conclusion with compact period tests,
cusp charts, comparison of cochains and harmonic coefficient laws. -/
theorem taylor_from_periods (hw : RayGenerator p w)
    (P : PeriodTests N Z D)
    (E : Ends.Coordinates T p V) (hc : Ends.Convolution E w S)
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
  obtain ⟨σ,hσ⟩ := cusp_from_periods hw P E hc R hs M hx he hn
  exact ⟨σ,hσ,hσ.geometric_data (level_ne_zero p)⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.PeriodTests.relations
#print axioms NumberFieldES.Taylor.cusp_from_periods
#print axioms NumberFieldES.Taylor.Matches.geometric_data
#print axioms NumberFieldES.Taylor.taylor_from_periods

