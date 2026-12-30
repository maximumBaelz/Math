import ESKunCalc

/-!
The first-coordinate contraction. Inverting Künneth is legitimate on the
entire direct sum. We do not assume that the inverse respects its grading.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open CategoryTheory AlgebraicGeometry MainClauses.ArithmeticGeometry.Chow
open CharactersWithLocalConditions (Qb)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsVariety)
open scoped TensorProduct
namespace NumberFieldES.Kun
variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} {i j k : ℕ}

variable {p q μ : Y ⟶ X} {f : X ⟶ Spec (.of Qb)}
    {e : Spec (.of Qb) ⟶ X} {a : X ⟶ Y}
    (hk : Function.Bijective (κ ℓ p q)) (L : H ℓ X 1 →ₗ[ℚ_[ℓ]] ℚ_[ℓ])

def cut : Total ℓ Y →ₗ[ℚ_[ℓ]] Total ℓ X :=
  TensorProduct.lift ((LinearMap.lsmul ℚ_[ℓ] (Total ℓ X)).comp (L.comp (π ℓ X 1))) ∘ₗ
    (LinearEquiv.ofBijective (κ ℓ p q) hk).symm.toLinearMap

theorem cut_pure (u v : Total ℓ X) :
    cut hk L (κ ℓ p q (u ⊗ₜ[ℚ_[ℓ]] v)) = L (π ℓ X 1 u) • v := by
  have he : (LinearEquiv.ofBijective (κ ℓ p q) hk).symm
      (κ ℓ p q (u ⊗ₜ[ℚ_[ℓ]] v)) = u ⊗ₜ[ℚ_[ℓ]] v :=
    (LinearEquiv.ofBijective (κ ℓ p q) hk).symm_apply_apply _
  unfold cut
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, TensorProduct.lift.tmul]
  rfl

theorem pure_one (ℓ : ℕ) [Fact ℓ.Prime] (g : Y ⟶ X) :
    pull g 0 (one ℓ X) = one ℓ Y := ((laws.1 ℓ Y).2.2 X g).1

theorem first
    (ha : a ≫ p = f ≫ e) (hb : a ≫ q = 𝟙 X)
    (hzero : ∀ u : H ℓ X 0, ∃ c : ℚ_[ℓ], u = c • one ℓ X)
    (hspec : ∀ i : ℕ, 0 < i → Subsingleton (H ℓ (Spec (.of Qb)) i))
    (x : H ℓ X 1) (w : Total ℓ Y) :
    cut hk L (cupTotal ℓ Y (pullTotal ℓ p (ι ℓ X 1 x)) w) = L x • pullTotal ℓ a w := by
  induction w using κ_induction hk.surjective with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, smul_add]
  | pure i j u v =>
    rw [cup_first, cut_pure, κ_pure, pull_cup, along_id a q hb]
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := hzero u
      simp only [map_smul, cup_unit_r, π_ι, pull_ι, pure_one, LinearMap.smul_apply,
        cup_unit, smul_smul, smul_eq_mul, mul_comm]
    | succ i =>
      rw [cup_ι rfl, π_ι_zero (by omega), map_zero, zero_smul,
        along_point ha hspec (by omega) u, map_zero, LinearMap.zero_apply, smul_zero]

theorem second (x : H ℓ X 1) (w : Total ℓ Y) :
    cut hk L (cupTotal ℓ Y (pullTotal ℓ q (ι ℓ X 1 x)) w) =
      -cupTotal ℓ X (ι ℓ X 1 x) (cut hk L w) := by
  induction w using κ_induction hk.surjective with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, neg_add]
  | pure i j u v =>
    rw [cup_second, map_smul, cut_pure, cut_pure, map_smul]
    by_cases hi : i = 1
    · subst i
      rw [pow_one, neg_one_smul]
    · rw [π_ι_zero hi, map_zero, zero_smul, smul_zero, neg_zero]

def total_contraction (μ : Y ⟶ X) (L : H ℓ X 1 →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : Module.End ℚ_[ℓ] (Total ℓ X) :=
  cut hk L ∘ₗ pullTotal ℓ μ

theorem total_contraction_car
    (ha : a ≫ p = f ≫ e) (hb : a ≫ q = 𝟙 X) (hc : a ≫ μ = 𝟙 X)
    (hprim : ∀ x : H ℓ X 1, pull μ 1 x = pull p 1 x + pull q 1 x)
    (hzero : ∀ u : H ℓ X 0, ∃ c : ℚ_[ℓ], u = c • one ℓ X)
    (hspec : ∀ i : ℕ, 0 < i → Subsingleton (H ℓ (Spec (.of Qb)) i))
    (x : H ℓ X 1) (y : Total ℓ X) :
    total_contraction hk μ L (cupTotal ℓ X (ι ℓ X 1 x) y) =
      L x • y - cupTotal ℓ X (ι ℓ X 1 x) (total_contraction hk μ L y) := by
  have hp : pullTotal ℓ μ (ι ℓ X 1 x) =
      pullTotal ℓ p (ι ℓ X 1 x) + pullTotal ℓ q (ι ℓ X 1 x) := by
    rw [pull_ι, hprim, map_add, pull_ι, pull_ι]
  unfold total_contraction
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_cup, hp, map_add,
    LinearMap.add_apply, map_add, first hk L ha hb hzero hspec, second hk L,
    along_id _ _ hc, sub_eq_add_neg]
end NumberFieldES.Kun
#print axioms NumberFieldES.Kun.total_contraction_car