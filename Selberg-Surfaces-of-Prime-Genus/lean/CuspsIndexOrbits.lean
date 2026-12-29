import CuspsIndexWidth
import Mathlib.NumberTheory.ModularForms.Cusps

/-! The actual cusp orbits of the arithmetic subgroup, with their scaling matrices. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface
open CongruenceSubgroup Matrix UpperHalfPlane ModularGroup SpecialLinearGroup OnePoint
open scoped MatrixGroups LinearAlgebra.Projectivization
variable {N : ℕ}

abbrev PrincipalCusps (N : ℕ) := CuspOrbits (Gamma N : Subgroup (GL (Fin 2) ℝ))

variable [NeZero N]

/-- The cusp represented by g⁻¹∞ modulo Γ(N). -/
def principalCusp (N : ℕ) [NeZero N] (g : G) : PrincipalCusps N :=
  cosetToCuspOrbit (Gamma N) ⟦g⟧

theorem principalCusp_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (principalCusp N) := by
  intro c
  obtain ⟨q, rfl⟩ := surjective_cosetToCuspOrbit (Gamma N) c
  exact ⟨q.out, congrArg _ (Quotient.out_eq q)⟩

private theorem infty_stabilizer (g : G) (hc : g 1 0 = 0) :
    ∃ m : ℤ, g = T ^ m ∨ g = -(T ^ m) := by
  have had := g.det_coe
  rw [det_fin_two, hc, mul_zero, sub_zero] at had
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with (⟨ha, hd⟩ | ⟨ha, hd⟩)
  · refine ⟨g 0 1, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
  · refine ⟨-(g 0 1), Or.inr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]

private theorem cusp_lifts_eq_iff (a b h : G) :
    mapGL ℝ h • (mapGL ℝ a⁻¹ • (∞ : OnePoint ℝ)) = mapGL ℝ b⁻¹ • (∞ : OnePoint ℝ) ↔
      (b * h * a⁻¹) 1 0 = 0 := by
  rw [map_inv _ b, eq_inv_smul_iff, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul,
    smul_infty_eq_self_iff]
  rw [mul_assoc]
  change ((b * (h * a⁻¹)) 1 0 : ℝ) = 0 ↔ _
  exact Int.cast_eq_zero

omit [NeZero N] in
/-- In the cusp coordinate a⁻¹∞, the *entire* stabilizer in Γ(N) consists
    exactly of translations by integral multiples of N. The negative lift cannot
    occur for N > 2, since otherwise -1 would be in Γ(N). -/
theorem principal_cusp_stabilizer (hn : 2 < N) (a h : G) :
    (h ∈ Gamma N ∧ mapGL ℝ h • (mapGL ℝ a⁻¹ • (∞ : OnePoint ℝ)) =
      mapGL ℝ a⁻¹ • (∞ : OnePoint ℝ)) ↔
      ∃ k : ℤ, h = a⁻¹ * T ^ ((N : ℤ) * k) * a := by
  rw [cusp_lifts_eq_iff, ← conjugate_gamma_iff a h]
  constructor
  · rintro ⟨hh, hc⟩
    obtain ⟨m, he | he⟩ := infty_stabilizer _ hc
    · rw [he, zpow_T_gamma_iff] at hh
      obtain ⟨k, rfl⟩ := hh
      exact ⟨k, by rw [← he, mul_assoc a⁻¹ _ a, inv_mul_cancel_right, inv_mul_cancel_left]⟩
    · rw [he] at hh
      have hd : (N : ℤ) ∣ m := (zpow_T_signed_iff m).mp (Or.inr hh)
      have hp := (zpow_T_gamma_iff m).mpr hd
      have hc := (Gamma N).mul_mem hh ((Gamma N).inv_mem hp)
      rw [neg_mul, mul_inv_cancel] at hc
      exact (neg_one_not_mem_gamma hn hc).elim
  · rintro ⟨k, rfl⟩
    rw [mul_assoc a _ a⁻¹, mul_inv_cancel_right, mul_inv_cancel_left, zpow_T_gamma_iff]
    exact ⟨dvd_mul_right _ _, by simp [coe_T_zpow]⟩

theorem principalCusp_eq_iff (a b : G) :
    principalCusp N a = principalCusp N b ↔
    ∃ h ∈ Gamma N, (b * h * a⁻¹) 1 0 = 0 := by
  rw [eq_comm, principalCusp, principalCusp, cosetToCuspOrbit_apply_mk,
    cosetToCuspOrbit_apply_mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, hm⟩, he⟩
    obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hm
    exact ⟨k, hk, (cusp_lifts_eq_iff a b k).mp (congrArg Subtype.val he)⟩
  · rintro ⟨k, hk, he⟩
    exact ⟨⟨mapGL ℝ k, Subgroup.mem_map.mpr ⟨k, hk, rfl⟩⟩,
      Subtype.ext ((cusp_lifts_eq_iff a b k).mpr he)⟩

theorem cusp_eq_cycle_iff (a b : G) :
    principalCusp N a = principalCusp N b ↔ sheetCycle N a = sheetCycle N b := by
  rw [principalCusp_eq_iff, sheetCycle_eq_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨h, hh, he⟩
    obtain ⟨m, hp | hn⟩ := infty_stabilizer _ he
    · refine ⟨T ^ m, Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩, h⁻¹,
        Or.inl ((Gamma N).inv_mem hh), ?_⟩
      rw [← hp, inv_mul_cancel_right, mul_inv_cancel_right]
    · refine ⟨T ^ m, Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩, -h⁻¹,
        Or.inr (by rw [neg_neg]; exact (Gamma N).inv_mem hh), ?_⟩
      rw [← neg_mul_neg (T ^ m * a), neg_neg, ← neg_mul, ← hn,
        inv_mul_cancel_right, mul_inv_cancel_right]
  · rintro ⟨x, hx, k, hk, rfl⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rcases (signedGamma N).inv_mem hk with h | h
    · refine ⟨_, h, ?_⟩
      rw [mul_inv_cancel_right, mul_inv_cancel_right]
      simp [coe_T_zpow]
    · refine ⟨_, h, ?_⟩
      rw [mul_neg, mul_inv_cancel_right, neg_mul, mul_inv_cancel_right]
      simp [coe_T_zpow]

/-- Actual cusp orbits, as cycles on the projective sheets. -/
def cuspsEquivCycles (N : ℕ) [NeZero N] : PrincipalCusps N ≃ CuspCycles N :=
  let r := Function.surjInv (principalCusp_surjective N)
  have e (c : PrincipalCusps N) : principalCusp N (r c) = c :=
    Function.surjInv_eq (principalCusp_surjective N) c
  Equiv.ofBijective (fun c => sheetCycle N (r c)) <| by
    constructor
    · intro c d h
      have h' := (cusp_eq_cycle_iff _ _).mpr h
      rwa [e, e] at h'
    · intro c
      obtain ⟨g, rfl⟩ := sheetCycle_surjective N c
      exact ⟨principalCusp N g, (cusp_eq_cycle_iff _ _).mp (e _)⟩

def cuspsEquivDoubleCosets (N : ℕ) [NeZero N] : PrincipalCusps N ≃ CuspDoubleCosets N :=
  (cuspsEquivCycles N).trans (doubleCosetsEquivCycles N).symm

theorem card_principal_cusps (N : ℕ) [NeZero N] :
    Nat.card (PrincipalCusps N) = Nat.card (Sheets N) / N := by
  rw [Nat.card_congr (cuspsEquivDoubleCosets N), card_cusp_double_cosets (NeZero.pos N)]

end Fill.Surface
