import ESKunBase
/-! The cup product, pullback, and the Künneth map on the total direct sum. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open CategoryTheory AlgebraicGeometry MainClauses.ArithmeticGeometry.Chow
open CharactersWithLocalConditions (Qb)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsVariety)
open scoped TensorProduct
namespace NumberFieldES.Kun
variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{0}} {i j k : ℕ}

theorem laws : Laws := Results.hasse_weil_smooth_proper.2.2.1.1.2.1

theorem weil (ℓ : ℕ) [Fact ℓ.Prime] :
    UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ) :=
  Results.hasse_weil_smooth_proper.2.1.2.2.2.1 ℓ

theorem cup_assoc (x y z : Total ℓ X) :
    cupTotal ℓ X (cupTotal ℓ X x y) z = cupTotal ℓ X x (cupTotal ℓ X y z) := by
  induction x using total_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | incl i x =>
    induction y using total_induction with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | incl j y =>
      induction z using total_induction with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | incl k z =>
        rw [cup_ι (rfl : i + j = _), cup_ι (rfl : i + j + k = _),
          cup_ι (rfl : j + k = _), cup_ι (Nat.add_assoc i j k).symm,
          (laws.1 ℓ X).1 i j k _ _ _ rfl rfl rfl (Nat.add_assoc i j k).symm]

theorem pull_cup (f : Y ⟶ X) (x y : Total ℓ X) :
    pullTotal ℓ f (cupTotal ℓ X x y) = cupTotal ℓ Y (pullTotal ℓ f x) (pullTotal ℓ f y) := by
  induction x using total_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | incl i x =>
    induction y using total_induction with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | incl j y =>
      rw [cup_ι (rfl : i+j = _), pull_ι, pull_ι, pull_ι, cup_ι rfl,
        ((laws.1 ℓ Y).2.2 X f).2 i j _ rfl x y]

theorem cup_sign (x : H ℓ X 1) (y : H ℓ X i) :
    cupTotal ℓ X (ι ℓ X 1 x) (ι ℓ X i y) =
      (-1 : ℚ_[ℓ]) ^ i • cupTotal ℓ X (ι ℓ X i y) (ι ℓ X 1 x) := by
  rw [cup_ι (Nat.add_comm 1 i), cup_ι rfl, (laws.1 ℓ X).2.1 1 i (i+1)
    (Nat.add_comm 1 i) rfl x y, one_mul, map_smul]

theorem cup_unit (x : H ℓ X i) :
    cupTotal ℓ X (ι ℓ X 0 (one ℓ X)) (ι ℓ X i x) = ι ℓ X i x := by
  have hu : Pushforward := Results.hasse_weil_smooth_proper.2.2.1.1.2.2.1
  rw [cup_ι (Nat.zero_add i), (hu ℓ).1 X i (Nat.zero_add i) x]

theorem cup_unit_r (x : H ℓ X 1) :
    cupTotal ℓ X (ι ℓ X 1 x) (ι ℓ X 0 (one ℓ X)) = ι ℓ X 1 x := by
  rw [cup_sign, cup_unit, pow_zero, one_smul]

theorem along_id (a : X ⟶ Y) (b : Y ⟶ X) (he : a ≫ b = 𝟙 X) (x : Total ℓ X) :
    pullTotal ℓ a (pullTotal ℓ b x) = x := by
  induction x using total_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | incl i x =>
    rw [pull_ι, pull_ι]
    congr 1
    exact LinearMap.congr_fun (((weil ℓ).pull_comp a b i).symm.trans
      ((congrArg (fun u => pull (ℓ := ℓ) u i) he).trans ((weil ℓ).pull_id X i))) x

theorem along_point {f : X ⟶ Spec (.of Qb)} {e : Spec (.of Qb) ⟶ X} {a : X ⟶ Y}
    {p : Y ⟶ X} (he : a ≫ p = f ≫ e)
    (hspec : ∀ i : ℕ, 0 < i → Subsingleton (H ℓ (Spec (.of Qb)) i))
    (hi : 0 < i) (x : H ℓ X i) :
    pullTotal ℓ a (pullTotal ℓ p (ι ℓ X i x)) = 0 := by
  have h : pull e i x = 0 := (hspec i hi).elim _ _
  have eq : pull a i (pull p i x) = pull f i (pull e i x) :=
    LinearMap.congr_fun (((weil ℓ).pull_comp a p i).symm.trans
      ((congrArg (fun u => pull (ℓ := ℓ) u i) he).trans ((weil ℓ).pull_comp f e i))) x
  rw [pull_ι, pull_ι, eq, h, map_zero, map_zero]

theorem κ_pure (p q : Y ⟶ X) (u v : Total ℓ X) :
    κ ℓ p q (u ⊗ₜ[ℚ_[ℓ]] v) = cupTotal ℓ Y (pullTotal ℓ p u) (pullTotal ℓ q v) := by
  rw [κ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]

theorem cup_first (p q : Y ⟶ X) (x u v : Total ℓ X) :
    cupTotal ℓ Y (pullTotal ℓ p x) (κ ℓ p q (u ⊗ₜ[ℚ_[ℓ]] v)) =
      κ ℓ p q (cupTotal ℓ X x u ⊗ₜ[ℚ_[ℓ]] v) := by
  rw [κ_pure, κ_pure, pull_cup, cup_assoc]

theorem cup_second (p q : Y ⟶ X) (x : H ℓ X 1) (u : H ℓ X i) (v : Total ℓ X) :
    cupTotal ℓ Y (pullTotal ℓ q (ι ℓ X 1 x)) (κ ℓ p q (ι ℓ X i u ⊗ₜ[ℚ_[ℓ]] v)) =
      (-1 : ℚ_[ℓ]) ^ i • κ ℓ p q (ι ℓ X i u ⊗ₜ[ℚ_[ℓ]] cupTotal ℓ X (ι ℓ X 1 x) v) := by
  rw [κ_pure, κ_pure, pull_cup, ← cup_assoc, pull_ι, pull_ι, cup_sign,
    map_smul, LinearMap.smul_apply, cup_assoc]
end NumberFieldES.Kun