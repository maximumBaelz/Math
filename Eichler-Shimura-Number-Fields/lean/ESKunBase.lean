import Challenge
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open CategoryTheory AlgebraicGeometry MainClauses.ArithmeticGeometry.Chow
open CharactersWithLocalConditions (Qb)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsVariety)
open scoped TensorProduct
namespace NumberFieldES.Kun
variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} {i j k : ℕ}

abbrev ι (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (i : ℕ) :=
  DirectSum.lof ℚ_[ℓ] ℕ (H ℓ X) i

abbrev π (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (i : ℕ) :=
  DirectSum.component ℚ_[ℓ] ℕ (H ℓ X) i

abbrev κ (ℓ : ℕ) [Fact ℓ.Prime] (p q : Y ⟶ X) :=
  TensorProduct.lift ((cupTotal ℓ Y).compl₁₂ (pullTotal ℓ p) (pullTotal ℓ q))

@[simp] theorem π_ι (x : H ℓ X i) :
    π ℓ X i (ι ℓ X i x) = x := DirectSum.component.lof_self _ _ _

theorem π_ι_zero (h : i ≠ j) (x : H ℓ X i) :
    π ℓ X j (ι ℓ X i x) = 0 := by
  unfold π ι
  simp only [DirectSum.component.of, h, ↓reduceDIte]

@[simp] theorem pull_ι (f : X ⟶ Y) (x : H ℓ Y i) :
    pullTotal ℓ f (ι ℓ Y i x) = ι ℓ X i (pull f i x) := by
  unfold pullTotal ι
  rw [DirectSum.toModule_lof]
  rfl

theorem cup_ι (h : i + j = k) (x : H ℓ X i) (y : H ℓ X j) :
    cupTotal ℓ X (ι ℓ X i x) (ι ℓ X j y) = ι ℓ X k (adicCupProduct k h x y) := by
  subst k
  simp only [cupTotal, ι, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.compr₂_apply]

theorem κ_ι (p q : Y ⟶ X) (h : i + j = k) (x : H ℓ X i) (y : H ℓ X j) :
    κ ℓ p q (ι ℓ X i x ⊗ₜ[ℚ_[ℓ]] ι ℓ X j y) =
    ι ℓ Y k (adicCupProduct k h (pull p i x) (pull q j y)) := by
  rw [κ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, pull_ι, pull_ι, cup_ι h]

@[elab_as_elim]
theorem total_induction {motive : Total ℓ X → Prop} (x : Total ℓ X)
    (zero : motive 0) (incl : ∀ i (u : H ℓ X i), motive (ι ℓ X i u))
    (add : ∀ u v, motive u → motive v → motive (u+v)) : motive x :=
  DirectSum.induction_on x zero incl add

@[elab_as_elim]
theorem κ_induction {p q : Y ⟶ X} (hs : Function.Surjective (κ ℓ p q))
    {motive : Total ℓ Y → Prop} (z : Total ℓ Y)
    (zero : motive 0)
    (pure : ∀ i j (x : H ℓ X i) (y : H ℓ X j),
      motive (κ ℓ p q (ι ℓ X i x ⊗ₜ[ℚ_[ℓ]] ι ℓ X j y)))
    (add : ∀ u v, motive u → motive v → motive (u+v)) : motive z := by
  obtain ⟨w,rfl⟩ := hs z
  induction w using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul x y =>
    induction x using total_induction with
    | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero
    | add _ _ hx hy => rw [TensorProduct.add_tmul, map_add]; exact add _ _ hx hy
    | incl i x =>
      induction y using total_induction with
      | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero
      | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add]; exact add _ _ hx hy
      | incl j y => exact pure i j x y

end NumberFieldES.Kun