import CuspsIndexOrbits

/-! Width in mathlib's strict and projective conventions for every scaled cusp. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface
open CongruenceSubgroup Matrix SpecialLinearGroup OnePoint
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise
variable {N : ℕ}

theorem principal_periods (N : ℕ) :
    (Gamma N : Subgroup (GL (Fin 2) ℝ)).periods = AddSubgroup.zmultiples (N : ℝ) := by
  have h := strictPeriods_Gamma N
  refine le_antisymm ?_ (h ▸ (Subgroup.strictPeriods_le_periods
    (Gamma N : Subgroup (GL (Fin 2) ℝ))))
  intro x hx
  rw [Subgroup.periods, Subgroup.mem_strictPeriods_iff, Subgroup.mem_adjoinNegOne_iff] at hx
  rcases hx with h₁ | h₂
  · rw [← h, Subgroup.mem_strictPeriods_iff]
    exact h₁
  · obtain ⟨g, hg, he⟩ := Subgroup.mem_map.mp h₂
    have hneg : (g 0 1 : ℝ) = -x := by simpa using congr_arg (· 0 1) he
    have hd := (Gamma_mem.mp hg).2.1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    obtain ⟨k, hk⟩ := hd
    have hval : x = -((N : ℝ) * k) := by simpa [hk] using congrArg Neg.neg hneg.symm
    refine ⟨-k, ?_⟩
    simp [hval, mul_comm]

theorem principal_width_infty (N : ℕ) [NeZero N] :
    (Gamma N : Subgroup (GL (Fin 2) ℝ)).widthInfty = N := by
  have h := principal_periods N
  rw [Subgroup.periods_eq_zmultiples_widthInfty, eq_comm,
    AddSubgroup.zmultiples_eq_zmultiples_iff
      (not_isOfFinAddOrder_of_isAddTorsionFree (NeZero.ne _))] at h
  grind [Subgroup.widthInfty_nonneg, Nat.cast_nonneg]

theorem principal_scaled_width (N : ℕ) [NeZero N] (g : G) :
    (conjGL (Gamma N) (mapGL ℝ g) : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty = N ∧
    (conjGL (Gamma N) (mapGL ℝ g) : Subgroup (GL (Fin 2) ℝ)).widthInfty = N := by
  have e : conjGL (Gamma N) (mapGL ℝ g) = Gamma N :=
    (conjGL_coe (Gamma N) g).trans (Gamma_cong_eq_self N _)
  rw [e, strictWidthInfty_Gamma, principal_width_infty]
  exact ⟨rfl, rfl⟩

/-- Every parabolic fixed point of Γ(N) has a scaling matrix in SL₂(ℤ),
    and the projective and strict widths in this coordinate are both N. -/
theorem principal_width_at_cusp [NeZero N] {c : OnePoint ℝ}
    (hc : IsCusp c (Gamma N)) :
    ∃ g : G, c = mapGL ℝ g • ∞ ∧
      (conjGL (Gamma N) (mapGL ℝ g) : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty = N ∧
      (conjGL (Gamma N) (mapGL ℝ g) : Subgroup (GL (Fin 2) ℝ)).widthInfty = N := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
  obtain ⟨g, hg⟩ := hc
  exact ⟨g, hg, principal_scaled_width N g⟩

end Fill.Surface
