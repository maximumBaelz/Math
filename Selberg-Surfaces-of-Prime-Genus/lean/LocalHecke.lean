import ABridge
import FiniteCusp
import CuspEdge
import Plancherel
set_option autoImplicit false
noncomputable section

namespace Interface

/-- The precise projection of the first clause used by the weak bound.
This target can be transported from the gln result without the endpoint clause. -/
def FirstClause : Prop :=
  ∀ N > 0, ∀ χ : DirichletCharacter ℂ N, EigenformsClause χ

theorem firstClause (h : Forms) : FirstClause := fun n hn χ => (h n hn χ).1

theorem specOfFirst (s : FirstClause) : Fill.InputS := by
  intro M ψ F r hM h hg
  exact spectral (s M hM ψ) h hg

end Interface

namespace Selberg.NewTrace

/-- All the finite-dimensional spaces and their Hecke actions are constructed. -/
theorem all_fibres : Fibres :=
  fun _ hp μ _ => Fill.Lift.Slash.space_nonempty hp μ

end Selberg.NewTrace

namespace Fill.Surface
open Q
variable {N : ℕ} [NeZero N]

theorem fibres : HeckeFibres N :=
  fun μ _ _ => Lift.Slash.space_nonempty (pow_pos (NeZero.pos N) 2) μ

theorem principal_bound (s : Interface.FirstClause) : CuspidalBound N :=
  on_fibres (Interface.specOfFirst s) fibres

/-- The spectral threshold on the punctured quotient needs no metric on
its compactification. The upper bound is given by smooth test functions. -/
theorem cusp_exact (N : ℕ) [NeZero N] (s : Interface.FirstClause) (pl : Plancherel N) :
    cuspGap (area N) N = 1/4 := by
  refine le_antisymm (cuspGap_upper N) ?_
  have hu := Witness.exists_test (cuspArea (area N))
  have hv : Test (cuspArea (area N)) coords (tests N)
      (translate Witness.u (mean (cuspArea (area N)) Witness.u)) :=
    { hu with mem := hu.mem.1 }
  apply le_csInf
  · exact ⟨_,_,hv,rfl⟩
  rintro _ ⟨u,h,rfl⟩
  obtain ⟨x⟩ := pl u h
  exact (le_div_iff₀ h.norm).mpr (lower_series x (principal_bound s))

end Fill.Surface

