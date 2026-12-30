import ESMain
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open NumberField Module
open MainClauses.ArithmeticGeometry.AbelGeometry (Comparison)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open NumberFieldES.Lie
variable {k : Type} [Field k] [NumberField k] {P : Pair k ℂ} {ℓ : ℕ} [Fact ℓ.Prime]
    (T : Tate ℓ P.A)
/-- A matrix over ℚ_ℓ is detected by its action on the torsion quotient.
The proof uses the kernel of the Tate parametrisation at every scale. -/
theorem p_detects {A B : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]}
    (h : ∀ x, T.p (.ofAdd (A *ᵥ x)) = T.p (.ofAdd (B *ᵥ x))) : A = B := by
  apply Matrix.mulVec_injective
  funext x
  funext i
  by_contra hne
  let a := (A *ᵥ x) i - (B *ᵥ x) i
  have ha : a ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨b,hb⟩ := NormedField.exists_lt_norm ℚ_[ℓ] 1
  have hm := h ((b / a) • x)
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul] at hm
  have he : T.p (.ofAdd ((b/a) • (A *ᵥ x) - (b/a) • (B *ᵥ x))) = 1 := by
    change T.p (.ofAdd ((b/a) • (A *ᵥ x)) / .ofAdd ((b/a) • (B *ᵥ x))) = 1
    rw [map_div, hm, div_self']
  have hp := (T.ker _).mp he i
  rw [← smul_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, show (A *ᵥ x) i - (B *ᵥ x) i = a from rfl,
    div_mul_cancel₀ b ha] at hp
  exact hb.not_ge hp
/-- The endomorphism action is defined over ℚ_ℓ and commutes with Galois. -/
theorem raw (hc : Comparison k) :
    ∃ A : RawAction P (Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]),
      (∀ e x, T.p (.ofAdd (A.act e *ᵥ x)) = T.p (.ofAdd x) ≫ e.val) ∧
      ∀ e σ, A.act e * (T.ρ σ).val = (T.ρ σ).val * A.act e := by
  obtain ⟨b, _, h⟩ := hc ℓ
  have mats (e : EndZ P) : ∃ M : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ],
      ∀ x, T.p (.ofAdd (M *ᵥ x)) = T.p (.ofAdd x) ≫ e.val := by
    obtain ⟨M, hM, _⟩ := h P.A P.A T T e.val e.property
    exact ⟨M, hM⟩
  choose M hM using mats
  have ho (f : EndZ P) (hf : f.val = 𝟙 _) : M f = 1 := by
    apply p_detects T
    intro x
    rw [hM, hf, Category.comp_id, one_mulVec]
  have ha (f g u : EndZ P) (he : u.val = f.val * g.val) : M u = M f + M g := by
    apply p_detects T
    intro x
    rw [hM, he, comp_mul, add_mulVec]
    exact ((map_mul T.p (.ofAdd (M f *ᵥ x)) (.ofAdd (M g *ᵥ x))).trans
      (by rw [hM, hM])).symm
  have hm (f g u : EndZ P) (he : u.val = g.val ≫ f.val) : M u = M f * M g := by
    apply p_detects T
    intro x
    rw [hM, he, ← mulVec_mulVec, hM, hM, Category.assoc]
  refine ⟨⟨M,ho,ha,hm⟩, hM, ?_⟩
  change ∀ e σ, M e * (T.ρ σ).val = (T.ρ σ).val * M e
  intro e σ
  apply p_detects T
  intro x
  rw [← mulVec_mulVec, hM, ← mulVec_mulVec]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, T.gal, T.gal, hM, Over.comp_left, Category.assoc]

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.raw
