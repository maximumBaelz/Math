import ModularIndex

/-! The numerical genus formula for the principal modular curve. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

/-- The value given by the sheet count, cusp width and Gauss–Bonnet.
Its arithmetic estimates below apply to levels at least seven. -/
def compactGenus (N : ℕ) : ℝ :=
  1 + (Nat.card (Sheets N) : ℝ) * ((N:ℝ)-6) / (12*N)

theorem sheets_101 : Nat.card (Sheets 101) = 515100 := by
  have h := sheets_prime (show Nat.Prime 101 by decide) (by decide)
  omega

theorem compactGenus_101 : compactGenus 101 = 40376 := by
  rw [compactGenus, sheets_101]
  norm_num

variable {N : ℕ}

theorem compactGenus_bounds (hn : 7 ≤ N) :
    1 + (N:ℝ)^2 * ((N:ℝ)-6) / 48 < compactGenus N ∧
    compactGenus N ≤ 1 + (N:ℝ)^2 * ((N:ℝ)-6) / 24 := by
  have hn' : (7:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have hd : (0:ℝ) < (N:ℝ)-6 := by linarith
  obtain ⟨hl,hu⟩ := sheets_bounds (show 2 < N by omega)
  have hl' : (N:ℝ)^3 < 4 * (Nat.card (Sheets N) : ℝ) := by exact_mod_cast hl
  have hu' : 2 * (Nat.card (Sheets N) : ℝ) ≤ (N:ℝ)^3 := by exact_mod_cast hu
  unfold compactGenus
  constructor
  · apply add_lt_add_right
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [mul_lt_mul_of_pos_right hl' hd]
  · apply add_le_add_right
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hu' hd.le]

theorem compactGenus_gt_two (hn : 7 ≤ N) : 2 < compactGenus N := by
  have hn' : (7:ℝ) ≤ N := by exact_mod_cast hn
  have h : (7:ℝ)^2 * 1 ≤ (N:ℝ)^2 * ((N:ℝ)-6) := by gcongr; linarith
  linarith [(compactGenus_bounds hn).1]

theorem compactGenus_cubic (hn : 7 ≤ N) :
    (N:ℝ)^3 / 336 < compactGenus N ∧ compactGenus N ≤ (N:ℝ)^3 / 24 := by
  have hn' : (7:ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := compactGenus_bounds hn
  constructor
  · linarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr hn')]
  · nlinarith

end Fill.Surface
