import Tiles

/-! The projective index of the principal congruence subgroup. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open CongruenceSubgroup

theorem neg_one_not_mem_gamma {N : ℕ} (hn : 2 < N) : (-1 : G) ∉ Gamma N := by
  intro h
  have he : (-1 : ZMod N) = 1 := by simpa using (Gamma_mem.mp h).1
  rcases ZMod.neg_one_eq_one_iff.mp he with h | h <;> omega

theorem gamma_relIndex_signed {N : ℕ} (hn : 2 < N) :
    (Gamma N).relIndex (signedGamma N) = 2 := by
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨-1, Or.inr (by rw [neg_neg]; exact (Gamma N).one_mem), neg_one_not_mem_gamma hn, ?_⟩
  intro b hb
  rw [mul_neg, mul_one]
  exact Or.symm hb

/-- The two lifts of a projective coset in SL₂(ℤ)/Γ(N) are distinct for N > 2. -/
theorem twice_card_sheets {N : ℕ} (hn : 2 < N) :
    2 * Nat.card (Sheets N) = (Gamma N).index := by
  have hi := Subgroup.relIndex_mul_index (gamma_le_signed N)
  rw [gamma_relIndex_signed hn] at hi
  exact hi

end Fill.Surface
