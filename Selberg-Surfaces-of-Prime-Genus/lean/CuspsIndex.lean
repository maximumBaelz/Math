import CuspsIndexScaling
import CuspsIndexFree
import DomainQuotient
import GenusGrowthIntegral

/-! Width, cusp count, freeness, and the numerical genus determined by Gauss–Bonnet.

The quotient area, the cusp count and the triviality of all stabilizers are proved
unconditionally. Identifying an independently defined topological genus uses the
finite-area Gauss–Bonnet identity as an explicit hypothesis.
-/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set Real MeasureTheory CongruenceSubgroup UpperHalfPlane SLCount
variable {N : ℕ}

theorem sheets_eq_principal_cusps_mul (N : ℕ) [NeZero N] :
    Nat.card (Sheets N) = Nat.card (PrincipalCusps N) * N := by
  rw [Nat.card_congr (cuspsEquivCycles N), sheets_eq_cycles_mul]

theorem principal_cusps_jordan (hn : 2 < N) :
    Nat.card (PrincipalCusps N) = jordan N / 2 := by
  let : NeZero N := ⟨by omega⟩
  rw [card_principal_cusps, sheets_eq_jordan hn, Nat.mul_div_cancel_left _ (by omega)]

theorem principal_cusps_formula (hn : 2 < N) :
    (Nat.card (PrincipalCusps N) : ℝ) =
      (N:ℝ)^2 * (∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)^2)) / 2 := by
  let : NeZero N := ⟨by omega⟩
  apply mul_right_cancel₀ (show (N : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne N))
  rw [← Nat.cast_mul, ← sheets_eq_principal_cusps_mul, sheets_formula hn]
  ring

theorem principal_cusps_101 : Nat.card (PrincipalCusps 101) = 5100 := by
  rw [card_principal_cusps, sheets_101]

/-- This is an identity of real numbers calculated with the quotient measure and
    the actual arithmetic cusp orbits. It is valid at every level N ≥ 3. -/
theorem quotientArea_genus_identity (hn : 2 < N) :
    (quotientArea N).real univ =
      2 * π * (2 * compactGenus N - 2 + Nat.card (PrincipalCusps N)) := by
  let : NeZero N := ⟨by omega⟩
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [quotientArea_univ hn, compactGenus, sheets_eq_principal_cusps_mul, Nat.cast_mul]
  field_simp
  ring

/-- Assuming the classical area formula for a given genus, the genus is
    uniquely determined by the projective index and the common cusp width. -/
theorem genus_eq_of_gaussBonnet (hn : 2 < N) {genus : ℕ}
    (hGB : (quotientArea N).real univ =
      2 * π * (2 * (genus : ℝ) - 2 + Nat.card (PrincipalCusps N))) :
    (genus : ℝ) = compactGenus N := by
  have he := mul_left_cancel₀ (show (2:ℝ) * π ≠ 0 by positivity)
    (hGB.symm.trans (quotientArea_genus_identity hn))
  linarith

theorem genus_integer_of_gaussBonnet (hn : 7 ≤ N) {genus : ℕ}
    (hGB : (quotientArea N).real univ =
      2 * π * (2 * (genus : ℝ) - 2 + Nat.card (PrincipalCusps N))) :
    genus = 1 + (jordan N / 24) * (N - 6) := by
  have he := genus_eq_of_gaussBonnet (by omega : 2 < N) hGB
  rw [compactGenus_integral hn] at he
  exact_mod_cast he

theorem genus_101_of_gaussBonnet {genus : ℕ}
    (hGB : (quotientArea 101).real univ =
      2 * π * (2 * (genus : ℝ) - 2 + Nat.card (PrincipalCusps 101))) :
    genus = 40376 := by
  have he := genus_eq_of_gaussBonnet (by decide : 2 < 101) hGB
  rw [compactGenus_101] at he
  exact_mod_cast he

end Fill.Surface
