import ESTwoTorsion
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] {P : Pair K ℂ} {A : AbelianVariety K}

variable {r N : ℕ} (U : Power P A r)
namespace Power

/-- A power presentation has the full universal mapping property. -/
def points (h : P.A.EndRank N) (X : Over (Spec (.of K))) :
    (X ⟶ A.X) ≃* (Fin r → (X ⟶ P.A.X)) := by
  letI := commOfRank h
  letI := U.comm
  refine {
    toFun := fun a j => a ≫ U.pr j
    invFun := fun c => ∏ j, c j ≫ U.inc j
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }
  · intro a
    simp only
    simp_rw [Category.assoc]
    rw [← comp_prod, U.resolution, Category.comp_id]
  · intro c
    funext j
    simp only
    rw [prod_comp, Finset.prod_eq_single j]
    · rw [Category.assoc, U.diag, Category.comp_id]
    · intro i _ hi
      rw [Category.assoc, U.off _ _ hi, comp_one]
    · simp
  · intro a b
    funext j
    exact mul_comp a b (U.pr j)

def twoEquiv (h : P.A.EndRank N) :
    twoPoints A ≃ (Fin r → twoPoints P.A) := by
  let e := U.points h (specOver K (AlgebraicClosure K))
  refine {
    toFun := fun z j => ⟨e z.val j, ?_⟩
    invFun := fun c => ⟨e.symm (fun j => (c j).val), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change (e z.val ^ 2) j = 1
    rw [← map_pow, z.property, map_one]; rfl
  · have ht : (fun j => (c j).val) ^ 2 = 1 := by funext j; exact (c j).property
    exact (map_pow e.symm (fun j => (c j).val) 2).symm.trans ((congrArg e.symm ht).trans (map_one e.symm))
  · intro z
    exact Subtype.ext (e.symm_apply_apply _)
  · intro c
    funext j
    exact Subtype.ext (congrFun (e.apply_symm_apply (fun i => (c i).val)) j)

include U in
theorem dimension [NumberField K] (facts : CitedAbelianVarietyFacts)
    (h : P.A.EndRank N) :
    topologicalKrullDim A.X.left = (r : WithBot ℕ∞) * topologicalKrullDim P.A.X.left := by
  obtain ⟨g₀,h₀,t₀⟩ := dim_torsion facts P.A
  obtain ⟨g₁,h₁,t₁⟩ := dim_torsion facts A
  have e := Nat.card_congr (U.twoEquiv h)
  rw [Nat.card_fun, t₁, t₀, Nat.card_fin, ← pow_mul] at e
  have he : 2 * g₁ = 2 * g₀ * r := Nat.pow_right_injective (by decide : 1 < 2) e
  rw [h₁,h₀,← Nat.cast_mul]
  congr 1
  nlinarith
end Power
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.Power.dimension