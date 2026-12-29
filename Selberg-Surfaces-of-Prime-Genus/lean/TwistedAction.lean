import TwistedFormula
import SlashWeight
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

namespace Base
variable (B : Base M μ)

def termAt (l : Good M) (v : B.V) (z : ℍ) (i : Option (Fin l.val)) : ℂ :=
  B.form (B.D (weight l i) v) (branchAt l i z)

theorem as_sum (l : Good M) (v : B.V) (z : ℍ) :
    B.twist l v z = (Real.sqrt (l.val:ℝ):ℂ)⁻¹ * ∑ i, B.termAt l v z i := by
  rw [twist_apply,Fintype.sum_option,← Fin.sum_univ_eq_sum_range]
  simp only [termAt,weight,branchAt,map_one,Module.End.one_apply]
  rfl

theorem twist_invariant (l : Good M) (v : B.V) (g : SL(2,ℤ)) (hg : gammaOne M g)
    (z : ℍ) : B.twist l v (g • z : ℍ) = B.twist l v z := by
  choose h j eh ez using fun i => exists_split l i g
  have hi : Function.Injective j := by
    intro a b he
    have hb := eh b
    rw [← he] at hb
    exact param_inj g (h a) (h b) (eh a) hb
  have e : ∀ i, B.termAt l v (g • z) i = B.termAt l v z (j i) := by
    intro i
    rw [termAt,ez i,← B.act (wt_rep hg (eh i)),← Module.End.mul_apply,
      ← map_mul,inv_mul_cancel_right]
    rfl
  rw [B.as_sum,B.as_sum]
  simp_rw [e]
  exact congrArg _ (Equiv.sum_comp (Equiv.ofBijective j (Finite.injective_iff_bijective.mp hi))
    (B.termAt l v z))

end Base
end Fill.Lift.Slash

