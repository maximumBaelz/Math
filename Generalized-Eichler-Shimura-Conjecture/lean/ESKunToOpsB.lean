import ESKunBase
import ESLeftCup
import ESExteriorOps
/-!
# Degree projections of the contraction

The total contraction itself need not be known to have pure degree −1.
Projecting on adjacent bidegrees gives the required identities.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open CategoryTheory AlgebraicGeometry MainClauses.ArithmeticGeometry.Chow
open NumberFieldES.Taylor
namespace NumberFieldES.Kun

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{0}}

theorem project_zero (x : H ℓ X 1) (z : Total ℓ X) :
    π ℓ X 0 (cupTotal ℓ X (ι ℓ X 1 x) z) = 0 := by
  induction z using total_induction with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | incl i y =>
    rw [cup_ι (Nat.add_comm 1 i), π_ι_zero (Nat.succ_ne_zero i)]

theorem project_succ (x : H ℓ X 1) (z : Total ℓ X) (r : ℕ) :
    π ℓ X (r+1) (cupTotal ℓ X (ι ℓ X 1 x) z) = leftCup ℓ X r x (π ℓ X r z) := by
  induction z using total_induction with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | incl i y =>
    rw [cup_ι (Nat.add_comm 1 i)]
    by_cases h : i = r
    · subst i; rw [π_ι, π_ι]; rfl
    · rw [π_ι_zero (show i+1 ≠ r+1 by omega), π_ι_zero h, map_zero]

def contraction (d : Module.End ℚ_[ℓ] (Total ℓ X)) (r : ℕ) :
    H ℓ X (r+1) →ₗ[ℚ_[ℓ]] H ℓ X r :=
  (π ℓ X r).comp (d.comp (ι ℓ X (r+1)))

variable {d : Module.End ℚ_[ℓ] (Total ℓ X)} {f : Module.Dual ℚ_[ℓ] (H ℓ X 1)}
  (hd : ∀ (x : H ℓ X 1) (y : Total ℓ X),
    d (cupTotal ℓ X (ι ℓ X 1 x) y) = f x • y - cupTotal ℓ X (ι ℓ X 1 x) (d y))

include hd in
theorem degree_zero (x : H ℓ X 1) (y : H ℓ X 0) :
    contraction d 0 (leftCup ℓ X 0 x y) = f x • y := by
  unfold contraction leftCup
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← cup_ι (Nat.add_comm 1 0), hd,
    map_sub, map_smul, π_ι, project_zero, sub_zero]

include hd in
theorem degree_succ (r : ℕ) (x : H ℓ X 1) (y : H ℓ X (r+1)) :
    contraction d (r+1) (leftCup ℓ X (r+1) x y) +
      leftCup ℓ X r x (contraction d r y) = f x • y := by
  rw [← eq_sub_iff_add_eq]
  unfold contraction leftCup
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← cup_ι (Nat.add_comm 1 (r+1)), hd,
    map_sub, map_smul, π_ι, project_succ]
  rfl


def assemble {d : ℕ} [∀ i, FiniteDimensional ℚ_[ℓ] (H ℓ X i)]
    (hhi : ∀ i, 2*d < i → Subsingleton (H ℓ X i))
    (b : Module.Basis (Fin (2*d)) ℚ_[ℓ] (H ℓ X 1)) (a : X ⟶ X)
    (ht : LinearMap.trace ℚ_[ℓ] (H ℓ X 0) (pull a 0) = 1)
    (D : (H ℓ X 1 →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) → Module.End ℚ_[ℓ] (Total ℓ X))
    (hD : ∀ L x y, D L (cupTotal ℓ X (ι ℓ X 1 x) y) =
      L x • y - cupTotal ℓ X (ι ℓ X 1 x) (D L y)) :
    ExteriorOps ℚ_[ℓ] (2*d) (H ℓ X) (pull a) where
  b := b
  L := leftCup ℓ X
  D r i := contraction (D (b.coord i)) r
  above := hhi
  tr_zero := ht
  car0 i := degree_zero (f := b.coord i) (d := D (b.coord i)) (hD (b.coord i))
  car r i := degree_succ (f := b.coord i) (d := D (b.coord i)) (hD (b.coord i)) r
  anti := leftCup_anti ℓ X
  natural := leftCup_natural ℓ X a

end NumberFieldES.Kun
#print axioms NumberFieldES.Kun.assemble

