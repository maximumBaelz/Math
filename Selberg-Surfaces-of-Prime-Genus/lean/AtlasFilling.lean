import AtlasEquivariance
import Curvature
set_option autoImplicit false
noncomputable section
open UpperHalfPlane
namespace Fill.Surface

variable {N : ℕ} {f : ℂ → ℂ} {F : X → ℝ}

/-- The only metric information needed is its expression as the disk
pullback in the cusp coordinate. -/
theorem uniformized_of_disk (hn : 0 < N) (hf : Disc.Immersion f)
    (he : ∀ z : ℍ, F (pr z) = logRatio N f z) : Uniformized N F :=
  uniformized_of_developing (diskLift_local hn hf he) (logRatio_extension hn hf he)

theorem uniformized_disk (hn : 0 < N) (hf : Disc.Immersion f) (hm : ModularDisk N f) :
    Uniformized N (ratioOnBase hm) :=
  uniformized_of_disk hn hf (ratioOnBase_pr hm)

/-- Given holomorphic lifts of the modular action, both modular invariance
and all the analytic conditions in `Uniformized` follow. -/
theorem uniformized_equivariant (hn : 0 < N) (hf : Disc.Immersion f)
    (he : EquivariantDisk N f) :
    Uniformized N (ratioOnBase (he.modular hn hf)) :=
  uniformized_disk hn hf (he.modular hn hf)

end Fill.Surface
