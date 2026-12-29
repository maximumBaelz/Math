import Interface
import Diamonds
set_option autoImplicit false
noncomputable section
namespace Selberg
open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff
namespace NewTrace

variable {q r : ℕ} {a b : ℤ} {f u : TestFn} {μ : ℝ}

theorem add_cusp {M : ℕ} (hf : Cusp M f μ) (hu : Cusp M u μ)
    (hne : ∃ z : ℍ, (f+u) z ≠ 0) : Cusp M (f+u) μ := by
  refine ⟨⟨hf.1.1.add hu.1.1,hne,?_⟩,?_,?_,?_⟩
  · intro z
    have hs {v : TestFn} (hv : Cusp M v μ) : ContDiffAt ℝ 2 v (z:ℂ) :=
      (hv.1.1.contDiffAt (Fill.Lift.openH.mem_nhds
        (show (z:ℂ) ∈ Fill.Lift.H from z.im_pos))).of_le (by simp)
    rw [(hs hf).laplacian_add (hs hu),Pi.add_apply,mul_add,hf.1.2.2,hu.1.2.2,mul_add]
  · intro g hg z
    rw [Pi.add_apply,Pi.add_apply,hf.2.1 g hg,hu.2.1 g hg]
  · obtain ⟨c,hc⟩ := hf.2.2.1
    obtain ⟨d,hd⟩ := hu.2.2.1
    exact ⟨c+d,fun z => (norm_add_le (f z) (u z)).trans (add_le_add (hc z) (hd z))⟩
  · intro g y hy
    change (∫ x in (0:ℝ)..(M:ℝ), Fill.Lift.slice f g hy x + Fill.Lift.slice u g hy x) = 0
    rw [intervalIntegral.integral_add
      ((Fill.Lift.slice_cont (f:=f) hf.1.1 g hy).intervalIntegrable _ _)
      ((Fill.Lift.slice_cont (f:=u) hu.1.1 g hy).intervalIntegrable _ _)]
    exact (congrArg₂ (· + ·) (hf.2.2.2 g y hy) (hu.2.2.2 g y hy)).trans (zero_add _)

theorem one_form {M : ℕ} (hf : Cusp M f μ) : Fill.Lift.oneForm M f μ :=
  ⟨⟨hf.1.1,hf.1.2.1,hf.1.2.2,hf.2.2.1,hf.2.2.2⟩,
    fun g hg => hf.2.1 g hg.2.1⟩

theorem weak {M : ℕ} (hm : 0 < M) (s : Fill.InputS) (hf : Cusp M f μ)
    (ops : μ < 1/4 → Nonempty (Fill.Lift.Space M μ)) : 1/4 ≤ μ := by
  by_contra! h
  obtain ⟨p⟩ := ops h
  obtain ⟨χ,v,hv,ht⟩ := Fill.Lift.select p (one_form hf)
  obtain ⟨t,he⟩ := s M χ v μ hm hv ht
  linarith [sq_nonneg t]

end NewTrace
end Selberg

