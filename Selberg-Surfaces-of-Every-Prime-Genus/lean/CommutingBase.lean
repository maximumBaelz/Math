import Diamonds
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
namespace Lift


structure PreSpace (M : ℕ) (μ : ℝ) where
  V : Type
  [grp : AddCommGroup V]
  [vec : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  form : V →ₗ[ℂ] Form
  cusp : ∀ v, v ≠ 0 → oneForm M (form v) μ
  complete : ∀ f, oneForm M f μ → ∃ v, ∀ z : ℍ, form v z = f z
  D : (ZMod M)ˣ →* Module.End ℂ V
  T : Good M → Module.End ℂ V
  mixed : ∀ d l, Commute (D d) (T l)
  slash : ∀ g : SL(2, ℤ), (M:ℤ) ∣ g 1 0 → ∃ d : (ZMod M)ˣ,
    (d:ZMod M) = ((g 1 1 : ℤ):ZMod M) ∧
    ∀ v (z : ℍ), form v (g • z : ℍ) = form (D d v) z
  hecke : ∀ (l : Good M) v (z : ℍ), form (T l v) z =
    (Real.sqrt (l.val:ℝ) : ℂ)⁻¹ *
      (form (D (primeUnit l) v) ((l.val:ℂ)*z) +
         ∑ b ∈ Finset.range l.val, form v (((z:ℂ)+b)/l.val))

end Lift
end Fill
