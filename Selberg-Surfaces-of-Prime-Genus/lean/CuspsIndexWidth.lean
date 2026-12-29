import DomainIndex
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.ZMod.QuotientGroup

set_option autoImplicit false
noncomputable section
namespace Fill.Surface
open CongruenceSubgroup Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups
variable {N : ℕ}

theorem conjugate_gamma_iff (g a : G) :
    g * a * g⁻¹ ∈ Gamma N ↔ a ∈ Gamma N := by
  refine ⟨fun h => ?_, fun h => (Gamma_normal N).conj_mem a h g⟩
  simpa [mul_assoc] using (Gamma_normal N).conj_mem _ h g⁻¹

theorem conjugate_signed_iff (g a : G) :
    g * a * g⁻¹ ∈ signedGamma N ↔ a ∈ signedGamma N := by
  change (_ ∈ Gamma N ∨ -(g * a * g⁻¹) ∈ Gamma N) ↔ (_ ∈ Gamma N ∨ -a ∈ Gamma N)
  rw [← neg_mul, ← mul_neg, conjugate_gamma_iff, conjugate_gamma_iff]

theorem zpow_T_gamma_iff (m : ℤ) :
    T ^ m ∈ Gamma N ↔ (N : ℤ) ∣ m := by
  simp [coe_T_zpow, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem zpow_T_signed_iff (m : ℤ) :
    T ^ m ∈ signedGamma N ↔ (N : ℤ) ∣ m := by
  refine ⟨fun h => ?_, fun h => Or.inl ((zpow_T_gamma_iff m).mpr h)⟩
  rcases h with h | h
  · exact (zpow_T_gamma_iff m).mp h
  · simpa [coe_T_zpow, ZMod.intCast_zmod_eq_zero_iff_dvd] using (Gamma_mem.mp h).2.1

/-- At every integral scaling matrix, the full and projective translation
    stabilizers have the same period lattice. -/
theorem principal_period_lattice (g : G) (m : ℤ) :
    (g * T ^ m * g⁻¹ ∈ Gamma N ↔ (N : ℤ) ∣ m) ∧
    (g * T ^ m * g⁻¹ ∈ signedGamma N ↔ (N : ℤ) ∣ m) := by
  rw [conjugate_gamma_iff, conjugate_signed_iff, zpow_T_signed_iff, zpow_T_gamma_iff]
  simp

theorem principal_cusp_width (hn : 0 < N) (g : G) :
    IsLeast {n : ℕ | 0 < n ∧ g * T ^ n * g⁻¹ ∈ signedGamma N} N := by
  have e (n : ℕ) : g * T ^ n * g⁻¹ ∈ signedGamma N ↔ N ∣ n := by
    exact_mod_cast (principal_period_lattice (N := N) g n).2
  exact ⟨⟨hn, (e N).mpr dvd_rfl⟩, fun n h => Nat.le_of_dvd h.1 ((e n).mp h.2)⟩

/-- The permutation of the sheets over the standard cusp has no shorter cycles. -/
theorem T_zpow_fix_iff (q : Sheets N) (m : ℤ) :
    T ^ m • q = q ↔ (N : ℤ) ∣ m := by
  refine Quotient.inductionOn q fun a => ?_
  change (QuotientGroup.mk (T ^ m * a) : Sheets N) = QuotientGroup.mk a ↔ _
  rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
  simpa using (principal_period_lattice (N := N) a⁻¹ m).2

theorem T_period (q : Sheets N) : MulAction.period T q = N := by
  have h (n : ℕ) : MulAction.period T q ∣ n ↔ N ∣ n := by
    rw [← MulAction.pow_smul_eq_iff_period_dvd]
    exact_mod_cast T_zpow_fix_iff q n
  exact Nat.dvd_antisymm ((h N).mpr dvd_rfl) ((h _).mp dvd_rfl)

abbrev CuspCycles (N : ℕ) := MulAction.orbitRel.Quotient (Subgroup.zpowers T) (Sheets N)
abbrev CuspDoubleCosets (N : ℕ) :=
  DoubleCoset.Quotient (Subgroup.zpowers T : Set G) (signedGamma N : Set G)

/-- The fiber above every cycle has exactly N sheets. -/
def sheetsEquivCycles (N : ℕ) : Sheets N ≃ CuspCycles N × ZMod N :=
  ((Subgroup.quotientEquivSigmaZMod (signedGamma N) T).trans <|
    Equiv.sigmaCongrRight fun q => Equiv.cast (congrArg ZMod (T_period q.out))).trans
    (Equiv.sigmaEquivProd _ _)

theorem sheets_eq_cycles_mul (N : ℕ) :
    Nat.card (Sheets N) = Nat.card (CuspCycles N) * N := by
  rw [Nat.card_congr (sheetsEquivCycles N), Nat.card_prod, Nat.card_zmod]

def sheetCycle (N : ℕ) (a : G) : CuspCycles N := ⟦(QuotientGroup.mk a : Sheets N)⟧

theorem sheetCycle_eq_iff (a b : G) :
    sheetCycle N a = sheetCycle N b ↔
    DoubleCoset.mk (Subgroup.zpowers T) (signedGamma N) a =
      DoubleCoset.mk (Subgroup.zpowers T) (signedGamma N) b := by
  rw [sheetCycle, sheetCycle, eq_comm, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    change (QuotientGroup.mk (x * a) : Sheets N) = QuotientGroup.mk b at h
    exact ⟨x, hx, _, QuotientGroup.eq.mp h, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨⟨x,hx⟩, ?_⟩
    change (QuotientGroup.mk (x * a) : Sheets N) = QuotientGroup.mk (x * a * y)
    rwa [QuotientGroup.eq, inv_mul_cancel_left]

theorem sheetCycle_surjective (N : ℕ) : Function.Surjective (sheetCycle N) := by
  intro q
  exact ⟨q.out.out, (congrArg (Quotient.mk _) (Quotient.out_eq q.out)).trans (Quotient.out_eq q)⟩

/-- Representatives use the convention g ↦ g⁻¹∞, so translations act on the left. -/
def doubleCosetsEquivCycles (N : ℕ) : CuspDoubleCosets N ≃ CuspCycles N :=
  Equiv.ofBijective (fun q => sheetCycle N q.out) <| by
    constructor
    · intro q r h
      have h' := (sheetCycle_eq_iff _ _).mp h
      rwa [DoubleCoset.out_eq', DoubleCoset.out_eq'] at h'
    · intro c
      obtain ⟨a, rfl⟩ := sheetCycle_surjective N c
      exact ⟨DoubleCoset.mk _ _ a, (sheetCycle_eq_iff _ _).mpr (DoubleCoset.out_eq' _)⟩

theorem card_cusp_double_cosets (hn : 0 < N) :
    Nat.card (CuspDoubleCosets N) = Nat.card (Sheets N) / N := by
  rw [Nat.card_congr (doubleCosetsEquivCycles N), sheets_eq_cycles_mul,
    Nat.mul_div_cancel _ hn]

end Fill.Surface
