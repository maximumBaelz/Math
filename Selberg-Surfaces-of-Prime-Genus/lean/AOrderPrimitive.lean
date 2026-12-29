import AOrderConic
import Mathlib.NumberTheory.Padics.RingHoms

/-! Integral representatives of projective points on the Hilbert conic. -/
set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
variable {p a b : ℕ} [Fact p.Prime]

/-- Divide all coordinates by one having maximal norm. No integrality or
    nonvanishing condition on the original projective representative is needed
    beyond the existence of a nontrivial field-valued solution. -/
theorem primitive_triple (h : ¬ ConicAnisotropic ℚ_[p] (a:ℚ) (b:ℚ)) :
    ∃ z x y : ℤ_[p], z^2 = a * x^2 + b * y^2 ∧ (z = 1 ∨ x = 1 ∨ y = 1) := by
  unfold ConicAnisotropic at h
  obtain ⟨z, h⟩ := not_forall.mp h
  obtain ⟨x, h⟩ := not_forall.mp h
  obtain ⟨y, h⟩ := not_forall.mp h
  obtain ⟨he, hn⟩ := not_imp.mp h
  push_cast at he
  obtain ⟨d, hz, hx, hy, hd⟩ :
      ∃ d : ℚ_[p], ‖z‖ ≤ ‖d‖ ∧ ‖x‖ ≤ ‖d‖ ∧ ‖y‖ ≤ ‖d‖ ∧ (z = d ∨ x = d ∨ y = d) := by
    rcases le_total ‖z‖ ‖x‖ with hzx | hxz
    · rcases le_total ‖x‖ ‖y‖ with hxy | hyx
      · exact ⟨y, hzx.trans hxy, hxy, le_rfl, .inr (.inr rfl)⟩
      · exact ⟨x, hzx, le_rfl, hyx, .inr (.inl rfl)⟩
    · rcases le_total ‖z‖ ‖y‖ with hzy | hyz
      · exact ⟨y, hzy, hxz.trans hzy, le_rfl, .inr (.inr rfl)⟩
      · exact ⟨z, le_rfl, hxz, hyz, .inl rfl⟩
  have hd0 : d ≠ 0 := by
    intro e
    simp [e] at hz hx hy
    exact hn ⟨hz, hx, hy⟩
  have he' (c : ℚ_[p]) (hc : ‖c‖ ≤ ‖d‖) : ‖c / d‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hd0)]
    exact hc
  refine ⟨⟨z/d, he' z hz⟩, ⟨x/d, he' x hx⟩, ⟨y/d, he' y hy⟩, ?_, ?_⟩
  · apply PadicInt.ext
    push_cast
    change (z/d)^2 = (a:ℚ_[p]) * (x/d)^2 + b * (y/d)^2
    rw [div_pow, div_pow, div_pow, he]
    ring
  · rcases hd with h | h | h
    · exact Or.inl (PadicInt.ext (show z / d = (1 : ℚ_[p]) by rw [h, div_self hd0]))
    · exact Or.inr (Or.inl (PadicInt.ext (show x / d = (1 : ℚ_[p]) by rw [h, div_self hd0])))
    · exact Or.inr (Or.inr (PadicInt.ext (show y / d = (1 : ℚ_[p]) by rw [h, div_self hd0])))

end Selberg.QuaternionOrder
