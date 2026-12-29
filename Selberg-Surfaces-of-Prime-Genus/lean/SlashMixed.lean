import SlashOperators
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

namespace Base
variable (B : Base M μ)

def Formula (T : Good M → Module.End ℂ B.V) := ∀ (l : Good M) v (z : ℍ),
  B.form (T l v) z = (Real.sqrt (l.val:ℝ) : ℂ)⁻¹ *
      (B.form (B.D (primeUnit l) v) ((l.val:ℂ)*z) +
         ∑ b ∈ Finset.range l.val, B.form v (((z:ℂ)+b)/l.val))

theorem mixed {T : Good M → Module.End ℂ B.V} (hT : B.Formula T)
    (d : (ZMod M)ˣ) (l : Good M) : Commute (B.D d) (T l) := by
  obtain ⟨g,hg,ea,eb,ec,ed⟩ := exists_compatible l d
  change B.D d * T l = T l * B.D d
  apply LinearMap.ext
  intro v
  apply B.ext_on
  intro z
  rw [Module.End.mul_apply, Module.End.mul_apply, B.act hg, hT, hT]
  apply congrArg (fun w : ℂ => (Real.sqrt (l.val:ℝ) : ℂ)⁻¹ * w)
  apply congrArg₂ (· + ·)
  · obtain ⟨h,hh,he⟩ := split_big l hg ec
    change B.form _ (dilate l.property.1.pos (g • z)) =
      B.form _ (dilate l.property.1.pos z)
    rw [he, ← B.act hh, ← Module.End.mul_apply, ← map_mul, mul_comm d,
      map_mul, Module.End.mul_apply]
  · apply Finset.sum_congr rfl
    intro b _
    obtain ⟨h,hh,he⟩ := split_small l hg ea eb ec ed b
    change B.form v (branch l b (g • z)) = B.form (B.D d v) (branch l b z)
    rw [he, B.act hh]

def toPreSpace (T : Good M → Module.End ℂ B.V) (hT : B.Formula T) :
    PreSpace M μ :=
  { V := B.V, form := B.form, cusp := B.cusp, complete := B.complete,
    D := B.D, T := T, mixed := B.mixed hT, slash := B.slash, hecke := hT }

def toSpace (T : Good M → Module.End ℂ B.V) (hT : B.Formula T) : Space M μ :=
  (B.toPreSpace T hT).toSpace

end Base
end Fill.Lift.Slash
