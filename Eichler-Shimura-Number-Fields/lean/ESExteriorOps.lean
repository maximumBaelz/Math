import Mathlib

/-!
# Multiplication and contraction in a bounded graded vector space

Only the action of degree one, its contractions, and naturality with
respect to one endomorphism are needed for the trace calculation.
-/
set_option autoImplicit false
noncomputable section
namespace NumberFieldES.Taylor

structure ExteriorOps (K : Type) [Field K] (n : ℕ)
    (H : ℕ → Type) [∀ r, AddCommGroup (H r)] [∀ r, Module K (H r)]
    [∀ r, FiniteDimensional K (H r)] (F : ∀ r, Module.End K (H r)) where
  b : Module.Basis (Fin n) K (H 1)
  L : ∀ r : ℕ, H 1 →ₗ[K] H r →ₗ[K] H (r+1)
  D : ∀ r : ℕ, Fin n → H (r+1) →ₗ[K] H r
  above : ∀ r, n < r → Subsingleton (H r)
  tr_zero : LinearMap.trace K (H 0) (F 0) = 1
  car0 : ∀ i x y, D 0 i (L 0 x y) = (b.repr x) i • y
  car : ∀ r i x y, D (r+1) i (L (r+1) x y) + L r x (D r i y) = (b.repr x) i • y
  anti : ∀ r x y z, L (r+1) x (L r y z) = -L (r+1) y (L r x z)
  natural : ∀ r x y, F (r+1) (L r x y) = L r (F 1 x) (F r y)

end NumberFieldES.Taylor

