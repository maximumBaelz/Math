import ESRealizationA
import ESMain

/-! Placing the standard external geometric inputs before the finite-place deduction. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
open NumberField Matrix Module
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place (IsRestriction)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open ESFrobenius
open scoped Classical

namespace NumberFieldES
open Block
variable {k : Fld} [NumberField k] {P : Pair k ℂ} [NumberField P.E]
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {ℓ : ℕ} [Fact ℓ.Prime] {Λ : Type} [Group Λ]

/-- External inputs on a common good fibre before applying any of the
    two-dimensional obstruction arguments. Specialization data includes
    the lifts of arithmetic Frobenius and inertia to the global representation.
    The determinant on the block is not a field in this record. -/
inductive CommonModel (E D : Type) [Field E] [NumberField E] [DivisionRing D]
    [CharZero D] [Algebra E D] (t : Rep k ℓ 2)
    (T : Λ →* GL (Fin 2) (PadicAlgCl ℓ)) (q : ℕ) : Prop where
  | mk {S R Γ G V : Type} [Ring S] [Algebra ℚ S] [FiniteDimensional ℚ S]
      [Ring R] [Nontrivial R] [Algebra ℚ R] [Algebra E R] [IsScalarTower ℚ E R]
      [Group Γ] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [TotallyDisconnectedSpace G] [Algebra E (PadicAlgCl ℓ)]
      [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module ℚ V] [IsScalarTower ℚ (PadicAlgCl ℓ) V]
      {a b : ℚ} {ha : a ≠ 0} {hb : b ≠ 0} {p f : ℕ}
      (hp : p.Prime) (hf : 0 < f) (hq : p^f = q)
      (reciprocity : Brauer.ClassFieldInput p (symbolCSA a b ha hb))
      (A : Realization E (PadicAlgCl ℓ) D S R Γ V (symbolCSA a b ha hb) (p^f))
      (s : GroupExtension Γ G profiniteZ.{0}) (hπ : Continuous s.rightHom)
      (J : G) (hJ : s.rightHom J = ESFrobenius.arithmetic) (ρ : G →* Block.Mat (PadicAlgCl ℓ))
      (hρ : ∀ x, ρ (s.inl x) = A.r (A.X x)) (hj : ρ J = A.r A.j)
      (W : Subgroup Γ) [W.Normal] (hW : IsPGroup p W) [IsCyclic (Γ ⧸ W)]
      (htame : ∀ x, QuotientGroup.mk' W (s.conjAct J x) = (QuotientGroup.mk' W x) ^ (p^f))
      (res : Λ →* G) (factor : ∀ u, (T u).val = ρ (res u))
      (inertia : ∀ x, ∃ g, (t g).val = ρ (s.inl x) ∧ ESDeter.cyclo k ℓ g = 1)
      (frob : ∃ g, (t g).val = ρ J ∧ ESDeter.cyclo k ℓ g = q)

theorem CommonModel.specialize (M : Lie.RationalModel P D) (idx : P.Index 2)
    {t : Rep k ℓ 2} {T : Λ →* GL (Fin 2) (PadicAlgCl ℓ)} {q : ℕ}
    (A : CommonModel P.E D t T q) (hdet : ∀ σ, (t σ).val.det = ESDeter.cyclo k ℓ σ) :
    Specialization P.E (PadicAlgCl ℓ) D Λ T q := by
  obtain ⟨hp,hf,hq,recip,B,s,hπ,J,hJ,ρ,hρ,hj,W,hW,ht,res,factor,hI,hF⟩ := A
  have hdi : ∀ x, (B.r (B.X x)).det = 1 := by
    intro x
    obtain ⟨g,hg,hc⟩ := hI x
    rw [← hρ,← hg,hdet,hc]
  have hdj : (B.r B.j).det = (q : PadicAlgCl ℓ) := by
    obtain ⟨g,hg,hc⟩ := hF
    exact (congrArg Matrix.det (hg.trans hj).symm).trans ((hdet g).trans hc)
  subst q
  exact .mk hp hf rfl recip.localTheory
    (B.fibre (M.relative_rank idx) hdi hdj) s hπ J hJ ρ hρ hj W hW ht res factor

/-- The semistable input is uniform in the abelian variety. The comparison
    input is used only after potential good reduction has been deduced.
    Neither a local parameter nor an automorphic form is an argument. -/
structure ExternalGeometry (k : Fld) [NumberField k] : Prop where
  integral : ∀ (P : Pair k ℂ) (v : Place k), IntegralStage P v
  fibre : ∀ (P : Pair k ℂ) [NumberField P.E] (D : Type)
      [DivisionRing D] [CharZero D] [Algebra P.E D],
      Lie.RationalModel P D → P.Index 2 → IsTotallyReal P.E →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (t : Rep k ℓ 2) (m : ℕ),
      Constituent P.A (fun e => ι.symm (P.φ e)) m t →
      ∀ v : Place k, (ℓ : 𝓞 k) ∉ v.asIdeal → PotentiallyGoodAt P.A v →
      ∀ T, IsRestriction t.toMonoidHom v T → CommonModel P.E D t T (Ideal.absNorm v.asIdeal)

theorem ExternalGeometry.apply (h : ExternalGeometry k) (π : CF k) : GeometryFor π := by
  intro P _ _ _ D _ _ _ M
  refine ⟨fun _ => h.integral P,?_⟩
  intro idx real ℓ _ ι t m ht det v away good T hT
  exact (h.fibre P D M idx real ℓ ι t m ht v away good T hT).specialize M idx det

theorem eichler_shimura (geometry : ExternalGeometry k) (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)), ArithmeticData π P d I ∧
      LocalData π P d I ∧ ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D)
        (_ : Algebra P.E D) (M : Lie.RationalModel P D), AlgebraData P d D M :=
  theorem_one π hp (geometry.apply π)

end NumberFieldES
#print axioms NumberFieldES.CommonModel.specialize
#print axioms NumberFieldES.ExternalGeometry.apply
#print axioms NumberFieldES.eichler_shimura
