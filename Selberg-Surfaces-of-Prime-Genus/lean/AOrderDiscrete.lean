import AOrder

/-! Discreteness from integral traces and one ramified place.
A trace-two element would be unipotent in a division algebra. -/

set_option autoImplicit false
noncomputable section
namespace Selberg
open QuaternionOrder Matrix
open scoped MatrixGroups

variable {Q : Family} {q r : ℕ} {Γ : Lattice}

/-- The norm-one quaternion lattice has no nontrivial unipotents. -/
theorem OrderModels.trace_two (h : OrderModels Q) (hΓ : Q q r Γ) (g : SL(2, ℝ))
    (hg : g ∈ Γ) (htr : g.val.trace = 2) : g = 1 := by
  obtain ⟨hq, _, _, a, b, _, _, ram, O, hO, σ, e⟩ := h q r Γ hΓ
  let : Fact q.Prime := ⟨hq⟩
  let : IsDomain (Extended ℚ_[q] a b) := (ram q).mpr (.inl rfl)
  obtain ⟨u, t, _, hu, eg, ht, et⟩ := trace_lift σ hO.1.1 e g hg
  have ht2 : t = 2 := by
    change g.val.trace = (t : ℝ) at et
    exact_mod_cast et.symm.trans htr
  have eq := unit_characteristic u hu
  rw [← ht, ht2] at eq
  have sq0 : (u - 1) * (u - 1) = 0 := by
    norm_num only [Int.cast_ofNat, map_ofNat, two_mul, sq] at eq
    rw [sub_mul, mul_sub, mul_one, one_mul]
    calc
      _ = u*u - (u+u) + 1 := by abel
      _ = 0 := eq
  have ee : extend ℚ_[q] (u - 1) * extend ℚ_[q] (u - 1) = 0 := by
    rw [← map_mul, sq0, map_zero]
  have he : extend ℚ_[q] (u - 1) = 0 := (mul_eq_zero.mp ee).elim id id
  have he' : u = 1 := sub_eq_zero.mp (extend_injective ℚ_[q] (he.trans (map_zero _).symm))
  apply Subtype.ext
  rw [← eg, he', map_one, SpecialLinearGroup.coe_one]

theorem OrderModels.discrete (h : OrderModels Q) (hΓ : Q q r Γ) :
    DiscreteTopology Γ := by
  obtain ⟨hq, _⟩ := h q r Γ hΓ
  let : Fact q.Prime := ⟨hq⟩
  let f : Γ → ℝ := fun g => g.val.val.trace
  have cf : Continuous f :=
    (continuous_subtype_val.comp (continuous_subtype_val : Continuous fun g : Γ => g.val)).matrix_trace
  have he : ({1} : Set Γ) = f ⁻¹' (Set.Ioo 1 3) := by
    ext g
    change g = 1 ↔ 1 < g.val.val.trace ∧ g.val.val.trace < 3
    constructor
    · intro hg
      subst g
      change 1 < (1 : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ).trace < 3
      norm_num [trace_fin_two]
    · rintro ⟨hl, hr⟩
      obtain ⟨t, ht, _⟩ := h.trace q r Γ hΓ g.val g.property
      change g.val.val.trace = (t : ℝ) at ht
      rw [ht] at hl hr
      have hlo : (1 : ℤ) < t := by exact_mod_cast hl
      have hhi : t < (3 : ℤ) := by exact_mod_cast hr
      have e : t = 2 := by omega
      apply Subtype.ext
      apply h.trace_two hΓ g.val g.property
      norm_num [ht, e]
  rw [discreteTopology_iff_isOpen_singleton_one, he]
  exact isOpen_Ioo.preimage cf

end Selberg

