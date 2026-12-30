import LieCocharA
import ESStage
/-! Semistable reduction via the cocharacter lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Module NumberField CategoryTheory
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open scoped Classical TensorProduct
namespace NumberFieldES
variable {k : Fld} {P : Pair k ℂ} {D : Type}
    [DivisionRing D] [CharZero D] [Algebra P.E D] {v : Place k}

/-- The geometric input uses only integral endomorphisms acting covariantly
on a finite free cocharacter lattice. No rational action is assumed. -/
inductive IntegralStage (P : Pair k ℂ) (v : Place k) : Prop where
  | mk {L : Type} [Field L] [NumberField L] [Algebra k L]
      (B : AbelianVariety L) (pr : B.X.left ⟶ P.A.X.left) (w : Place L)
      (bc : IsBaseChange (algebraMap k L) P.A.X B.X pr) (above : w.asIdeal.LiesOver v.asIdeal)
      (T : Type) [AddCommGroup T] [Module.Free ℤ T] [Module.Finite ℤ T]
      (a : Lie.RawAction P (Module.End ℤ T))
      (bound : (finrank ℤ T : WithBot ℕ∞) ≤ topologicalKrullDim P.A.X.left)
      (zero : finrank ℤ T = 0 → GoodReductionAt B w)

theorem IntegralStage.toSemistable (stage : IntegralStage P v) (M : Lie.RationalModel P D)
    (h : P.Index 2) : SemistableStage P D v := by
  obtain ⟨B, pr, w, bc, above, T, a, bound, zero⟩ := stage
  let X := ℚ ⊗[ℤ] T
  obtain ⟨ρ, _⟩ := Lie.RawAction.rational M a.extendScalars h
  let : Module D X := Module.compHom X ρ.toRingHom
  have : IsScalarTower ℚ D X := by
    constructor
    intro q d x
    change ρ (q • d) x = q • ρ d x
    exact DFunLike.congr_fun (map_smul ρ.toLinearMap q d) x
  have hr : finrank ℚ X = finrank ℤ T := Module.finrank_baseChange
  refine SemistableStage.mk B pr w bc above X ?_ ?_
  · rw [hr]
    exact bound
  · rw [hr]
    exact zero
end NumberFieldES
#print axioms NumberFieldES.IntegralStage.toSemistable