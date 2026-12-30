import ESKunContract
import ESKunToOpsB
/-!
Exterior operations on the actual cohomology supplied by the upstream package.
The differential is obtained by pulling back under addition, applying the inverse
Künneth map, pairing the first factor in degree one, and projecting the second.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open CategoryTheory AlgebraicGeometry MainClauses.ArithmeticGeometry.Chow
open CharactersWithLocalConditions (Qb)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsVariety)
open scoped TensorProduct
namespace NumberFieldES.Kun
variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}}


def ops {d : ℕ} {f : X ⟶ Spec (.of Qb)} {p q μ : Y ⟶ X} {j : X ⟶ Y} {e : Spec (.of Qb) ⟶ X}
    [∀ i, FiniteDimensional ℚ_[ℓ] (H ℓ X i)]
    (hv : IsVariety d f) (hpq : IsPullback p q f f) (hj₁ : j ≫ p = f ≫ e)
    (hj₂ : j ≫ q = 𝟙 X) (hjμ : j ≫ μ = 𝟙 X)
    (hprim : ∀ x : H ℓ X 1, pull μ 1 x = pull p 1 x + pull q 1 x)
    (hzero : ∀ x : H ℓ X 0, ∃ c : ℚ_[ℓ], x = c • one ℓ X)
    (hspec : ∀ i : ℕ, 0 < i → Subsingleton (H ℓ (Spec (.of Qb)) i))
    (hhi : ∀ i, 2*d < i → Subsingleton (H ℓ X i))
    (b : Module.Basis (Fin (2*d)) ℚ_[ℓ] (H ℓ X 1)) (a : X ⟶ X)
    (ht : LinearMap.trace ℚ_[ℓ] (H ℓ X 0) (pull a 0) = 1) :
    NumberFieldES.Taylor.ExteriorOps ℚ_[ℓ] (2*d) (H ℓ X) (pull a) := by
  have kun : Kunneth := Results.hasse_weil_smooth_proper.2.2.1.2.1
  have hk : Function.Bijective (κ ℓ p q) := (kun ℓ d d Y X X f f p q hpq).1 hv hv
  exact assemble hhi b a ht (total_contraction hk μ)
    (fun L => total_contraction_car hk L hj₁ hj₂ hjμ hprim hzero hspec)
end NumberFieldES.Kun
#print axioms NumberFieldES.Kun.ops