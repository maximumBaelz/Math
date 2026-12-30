import ESRationalSymbols
import ESCyclic

/-!
# Explicit comparison by change of quaternion basis

For centres of degree one, every possible obstruction has order three
or four. For a larger centre the same proof applies if no prime of
order at least five survives the elementary degree and congruence tests.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Module
open scoped TensorProduct
namespace NumberFieldES.Block

variable {p f n c : ℕ} {a b : ℚ} {ha : a ≠ 0} {hb : b ≠ 0}
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω] [Algebra E Ω]

private theorem trace_three {t : E} {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ 3) (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    t = -1 := by
  have he : ζ^2 + ζ + 1 = 0 := by
    apply (mul_eq_zero.mp (show (ζ-1)*(ζ^2 + ζ + 1) = 0 by
      linear_combination hζ.pow_eq_one)).resolve_left
    exact sub_ne_zero.mpr (hζ.ne_one (by decide))
  apply (algebraMap E Ω).injective
  rw [ht, map_neg, map_one]
  apply mul_right_cancel₀ (hζ.ne_zero (by decide))
  rw [add_mul, inv_mul_cancel₀ (hζ.ne_zero (by decide))]
  linear_combination he

omit [NumberField E] [CharZero Ω] in
private theorem trace_four {t : E} {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ 4) (ht : algebraMap E Ω t = ζ + ζ⁻¹) :
    t = 0 := by
  have he : ζ^2 = -1 := by
    apply (sq_eq_one_iff.mp (show (ζ^2)^2 = 1 from by rw [← pow_mul]; exact hζ.pow_eq_one)).resolve_left
    exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  apply (algebraMap E Ω).injective
  rw [ht, map_zero]
  apply mul_right_cancel₀ (hζ.ne_zero (by decide))
  rw [add_mul, inv_mul_cancel₀ (hζ.ne_zero (by decide))]
  linear_combination he

/-- Explicitly identify the two symbols over any centre in the two small orders. -/
theorem RationalModel.isomorphism (h : RationalModel p a b) (hp : p.Prime)
    (hn : n = 3 ∨ n = 4)
    (hc : (c = 1 ∧ p ∣ n) ∨ (c = p ^ f ∧ (p ∣ n ∨ n ∣ p ^ f + 1)))
    {t : E} {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) (ht : algebraMap E Ω t = ζ + ζ⁻¹)
    (ha' : t^2 - 4 ≠ 0) (hb' : -(c : E) ≠ 0) :
    Nonempty (E ⊗[ℚ] symbolCSA a b ha hb ≃ₐ[E] symbolCSA (t^2 - 4) (-(c : E)) ha' hb') := by
  rcases hn with rfl | rfl
  · apply (h.three hp hc).base_change ha hb ha' hb'
    · rw [trace_three hζ ht]
      norm_num
    · rw [map_neg, map_natCast]
  · apply (h.four hp hc).base_change ha hb ha' hb'
    · rw [trace_four hζ ht]
      norm_num
    · rw [map_neg, map_natCast]

/-- The test involves only natural numbers. -/
def SmallOrders (d p f : ℕ) : Prop :=
  ∀ n : ℕ, n.Prime → 5 ≤ n → n-1 ∣ 2*d → n ≠ p ∧ ¬ n ∣ p^f + 1

theorem smallOrders_one (p f : ℕ) : SmallOrders 1 p f := by
  intro n _ hn hd
  have := Nat.le_of_dvd (by decide : 0 < 2*1) hd
  omega

theorem RationalModel.comparison (h : RationalModel p a b) (hp : p.Prime)
    (hsmall : SmallOrders (finrank ℚ E) p f) :
    Comparison E Ω (symbolCSA a b ha hb) p f := by
  intro n c t ζ hn hshape hc hζ ht ha' hb'
  have horder : n = 3 ∨ n = 4 := by
    rcases hshape with hprime | h4
    · by_contra hh
      have hd := GoodReduction.totient_dvd_twice_degree (by omega : n ≠ 0) hζ ht
      rw [Nat.totient_prime hprime] at hd
      obtain ⟨hne,hnd⟩ := hsmall n hprime (by omega) hd
      have hno : ¬ p ∣ n := fun hpn => hne ((Nat.prime_dvd_prime_iff_eq hp hprime).mp hpn).symm
      exact hc.elim (fun h => hno h.2) (fun h => h.2.elim hno hnd)
    · exact Or.inr h4
  refine ⟨symbolCSA (t^2 - 4) (-(c : E)) ha' hb', ?_, IsBrauerEquivalent.refl _⟩
  exact h.isomorphism hp horder hc hζ ht ha' hb'

theorem RationalModel.comparison_degree_one (h : RationalModel p a b) (hp : p.Prime)
    (hE : finrank ℚ E = 1) :
    Comparison E Ω (symbolCSA a b ha hb) p f := by
  apply h.comparison hp
  rw [hE]
  exact smallOrders_one p f

/-- The fallback pair is used only when three and four both fail the
Frobenius congruence, so no identification is needed. -/
def rationalPresentation (p : ℕ) (a b : ℚ) : ℚ × ℚ :=
  if p = 2 then (-1,-1) else if p = 3 then (-3,-1) else
    if p % 4 = 3 then (-1,-(p : ℚ)) else if p % 3 = 2 then (-3,-(p : ℚ)) else (a,b)

theorem rationalPresentation_model (p : ℕ) (a b : ℚ) :
    RationalModel p (rationalPresentation p a b).1 (rationalPresentation p a b).2 := by
  unfold RationalModel rationalPresentation
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl
    norm_num
  · rintro rfl
    norm_num
  · intro hp h4
    simp [show p ≠ 2 by omega, show p ≠ 3 by omega, h4]
  · intro hp h4 h3
    simp [show p ≠ 2 by omega, show p ≠ 3 by omega, h4, h3]

/-- Over the rational centre this supplies the input of the geometric
noncommutation proof for every prime and every residue degree. -/
theorem comparison_rational (p f : ℕ) (hp : p.Prime) (a b : ℚ)
    (h₁ : (rationalPresentation p a b).1 ≠ 0) (h₂ : (rationalPresentation p a b).2 ≠ 0)
    (Ω : Type) [Field Ω] [CharZero Ω] :
    Comparison ℚ Ω
      (symbolCSA (rationalPresentation p a b).1 (rationalPresentation p a b).2 h₁ h₂) p f :=
  (rationalPresentation_model p a b).comparison_degree_one hp (finrank_self ℚ)


theorem rationalPresentation_negative (hp : p.Prime) (ha : a < 0) (hb : b < 0) :
    (rationalPresentation p a b).1 < 0 ∧ (rationalPresentation p a b).2 < 0 := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp.pos
  unfold rationalPresentation
  split_ifs <;> simp [hp',ha,hb]

/-- An explicit model with negative coefficients. This model can be used
whenever the Tate realization is expressed in these coordinates. -/
def rationalQuaternion (p : ℕ) (a b : ℚ) (hp : p.Prime) (ha : a < 0) (hb : b < 0) :
    CSA.{0,0} ℚ :=
  symbolCSA (rationalPresentation p a b).1 (rationalPresentation p a b).2
    (rationalPresentation_negative hp ha hb).1.ne
    (rationalPresentation_negative hp ha hb).2.ne

theorem negative_symbol_division (h₁ : a < 0) (h₂ : b < 0)
    (x : QuaternionAlgebra ℚ a 0 b) (hx : x ≠ 0) : ∃ y, y * x = 1 := by
  let N := x.re^2 + (-a)*x.imI^2 + (-b)*x.imJ^2 + (-a)*(-b)*x.imK^2
  have ha' : 0 < -a := neg_pos.mpr h₁
  have hb' : 0 < -b := neg_pos.mpr h₂
  have hn : 0 < N := by
    dsimp [N]
    by_cases hr : x.re = 0
    · by_cases hi : x.imI = 0
      · by_cases hj : x.imJ = 0
        · have hk : x.imK ≠ 0 := fun hk => hx (by ext <;> simp [hr,hi,hj,hk])
          positivity
        · positivity
      · positivity
    · positivity
  let z : QuaternionAlgebra ℚ a 0 b := ⟨x.re,-x.imI,-x.imJ,-x.imK⟩
  have hz : z*x = N • (1 : QuaternionAlgebra ℚ a 0 b) := by
    ext <;> simp [z,N] <;> ring
  exact ⟨N⁻¹ • z, by rw [smul_mul_assoc, hz, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]⟩

theorem rationalQuaternion_division (hp : p.Prime) (ha : a < 0) (hb : b < 0)
    (x : rationalQuaternion p a b hp ha hb) (hx : x ≠ 0) : ∃ y, y * x = 1 :=
  negative_symbol_division (rationalPresentation_negative hp ha hb).1
    (rationalPresentation_negative hp ha hb).2 x hx

theorem rationalQuaternion_comparison (hp : p.Prime) (ha : a < 0) (hb : b < 0)
    (hE : finrank ℚ E = 1) :
    Comparison E Ω (rationalQuaternion p a b hp ha hb) p f :=
  (rationalPresentation_model p a b).comparison_degree_one hp hE

end NumberFieldES.Block
#print axioms NumberFieldES.Block.rationalQuaternion_division
#print axioms NumberFieldES.Block.rationalQuaternion_comparison
#print axioms NumberFieldES.Block.RationalModel.isomorphism
#print axioms NumberFieldES.Block.RationalModel.comparison
#print axioms NumberFieldES.Block.comparison_rational
