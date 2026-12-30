import Challenge
/-!
# Left multiplication in degree one

The two laws are obtained from the cohomology ring laws in the gln
statements. Pullback is needed for arbitrary scheme endomorphisms.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open AlgebraicGeometry CategoryTheory
open MainClauses.ArithmeticGeometry.Chow

namespace NumberFieldES.Taylor
variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0})

def leftCup (r : ℕ) : H ℓ X 1 →ₗ[ℚ_[ℓ]] H ℓ X r →ₗ[ℚ_[ℓ]] H ℓ X (r+1) :=
  adicCupProduct (r+1) (Nat.add_comm 1 r)

theorem leftCup_anti (r : ℕ) (x y : H ℓ X 1) (z : H ℓ X r) :
    leftCup ℓ X (r+1) x (leftCup ℓ X r y z) =
      -leftCup ℓ X (r+1) y (leftCup ℓ X r x z) := by
  have h : Laws := Results.hasse_weil_smooth_proper.2.2.1.1.2.1
  obtain ⟨ha,hc,_⟩ := h.1 ℓ X
  have he : adicCupProduct 2 rfl x y = -adicCupProduct 2 rfl y x := by
    simpa using hc 1 1 2 rfl rfl x y
  unfold leftCup
  rw [← ha 1 1 r 2 (r+1) (r+1+1) rfl (Nat.add_comm 1 r) (by omega)
        (Nat.add_comm 1 (r+1)) x y z,
      ← ha 1 1 r 2 (r+1) (r+1+1) rfl (Nat.add_comm 1 r) (by omega)
        (Nat.add_comm 1 (r+1)) y x z,
      he, map_neg, LinearMap.neg_apply]

theorem leftCup_natural (g : X ⟶ X) (r : ℕ) (x : H ℓ X 1) (y : H ℓ X r) :
    pull g (r+1) (leftCup ℓ X r x y) = leftCup ℓ X r (pull g 1 x) (pull g r y) := by
  have h : Laws := Results.hasse_weil_smooth_proper.2.2.1.1.2.1
  exact ((h.1 ℓ X).2.2 X g).2 1 r (r+1) (Nat.add_comm 1 r) x y

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.leftCup_anti
#print axioms NumberFieldES.Taylor.leftCup_natural

