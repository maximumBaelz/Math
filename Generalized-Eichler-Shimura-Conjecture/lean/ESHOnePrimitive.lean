import ESKunBase
import ESHPoint

/-!
# Cohomology in degree one on the square

Use the Künneth surjection on total cohomology. Projecting to degree one
leaves only bidegrees (1,0) and (0,1). A section of the structure morphism
then gives two axes whose restrictions recover the two components.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory AlgebraicGeometry
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsVariety)
open MainClauses.ArithmeticGeometry.Chow
open CharactersWithLocalConditions (Qb)
open NumberFieldES.Kun
open scoped TensorProduct

namespace NumberFieldES.Cohomology
variable {ℓ d : ℕ} [Fact ℓ.Prime] {X W : Scheme.{0}} {f : X ⟶ Spec (.of Qb)}
  {e : Spec (.of Qb) ⟶ X} {p q μ : W ⟶ X} {u v : X ⟶ W}

/-- Project the total Künneth surjection to degree one. -/
theorem decompose_one [IsIntegral X] (hv : IsVariety d f) (hp : IsPullback p q f f)
    (z : H ℓ W 1) : ∃ a b : H ℓ X 1, pull p 1 a + pull q 1 b = z := by
  have hk : Kunneth := Results.hasse_weil_smooth_proper.2.2.1.2.1
  have hs : Function.Surjective (κ ℓ p q) := ((hk ℓ d d W X X f f p q hp).1 hv hv).2
  suffices h : ∀ w : Total ℓ W, ∃ a b : H ℓ X 1,
      pull p 1 a + pull q 1 b = π ℓ W 1 w by
    simpa only [π_ι] using h (ι ℓ W 1 z)
  intro w
  induction w using κ_induction hs with
  | zero =>
    exact ⟨0,0,by rw [map_zero,map_zero,map_zero,add_zero]⟩
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨a,b,ha⟩ := h₁
    obtain ⟨c,r,hc⟩ := h₂
    refine ⟨a+c,b+r,?_⟩
    rw [map_add,map_add,map_add,← ha,← hc,add_add_add_comm]
  | pure i j x y =>
    by_cases hij : i+j = 1
    · have casesIJ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
      rcases casesIJ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨c,rfl⟩ := zero_spanned hv x
        refine ⟨0,c • y,?_⟩
        rw [κ_ι p q (Nat.zero_add 1),π_ι,map_zero,zero_add,map_smul,map_smul,
          pull_one,map_smul,LinearMap.smul_apply,one_cup]
      · obtain ⟨c,rfl⟩ := zero_spanned hv y
        refine ⟨c • x,0,?_⟩
        rw [κ_ι p q (Nat.add_zero 1),π_ι,map_zero,add_zero,map_smul,map_smul,
          pull_one,map_smul,cup_one]
    · refine ⟨0,0,?_⟩
      rw [κ_ι p q rfl,π_ι_zero hij,map_zero,map_zero,add_zero]

private theorem pull_pair {Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (x : H ℓ Z 1) :
    pull a 1 (pull b 1 x) = pull (a ≫ b) 1 x :=
  (LinearMap.congr_fun ((weil ℓ).pull_comp a b 1) x).symm

private theorem pull_identity (x : H ℓ X 1) : pull (𝟙 X) 1 x = x :=
  LinearMap.congr_fun ((weil ℓ).pull_id X 1) x

/-- Restriction along the axes gives the two components of a class. -/
theorem recover_one [IsIntegral X] (hv : IsVariety d f) (hp : IsPullback p q f f)
    (hup : u ≫ p = 𝟙 X) (hvq : v ≫ q = 𝟙 X)
    (hvp : v ≫ p = f ≫ e) (huq : u ≫ q = f ≫ e) (z : H ℓ W 1) :
    pull p 1 (pull u 1 z) + pull q 1 (pull v 1 z) = z := by
  obtain ⟨a,b,rfl⟩ := decompose_one hv hp z
  have hc := pull_through_point ℓ f e 1 Nat.one_pos
  rw [map_add (pull u 1),map_add (pull v 1),pull_pair u p,pull_pair u q,
    pull_pair v p,pull_pair v q,hup,huq,hvp,hvq,hc,LinearMap.zero_apply,
    LinearMap.zero_apply,pull_identity,pull_identity,zero_add,add_zero]

/-- Every degree-one class is primitive for a law with two-sided identity. -/
theorem primitive [IsIntegral X] (hv : IsVariety d f) (hp : IsPullback p q f f)
    (hup : u ≫ p = 𝟙 X) (hvq : v ≫ q = 𝟙 X)
    (hvp : v ≫ p = f ≫ e) (huq : u ≫ q = f ≫ e)
    (huμ : u ≫ μ = 𝟙 X) (hvμ : v ≫ μ = 𝟙 X) (x : H ℓ X 1) :
    pull μ 1 x = pull p 1 x + pull q 1 x := by
  have h := (recover_one hv hp hup hvq hvp huq (pull μ 1 x)).symm
  rw [pull_pair u μ,pull_pair v μ,huμ,hvμ,pull_identity] at h
  exact h

end NumberFieldES.Cohomology

#print axioms NumberFieldES.Cohomology.decompose_one
#print axioms NumberFieldES.Cohomology.recover_one
#print axioms NumberFieldES.Cohomology.primitive
