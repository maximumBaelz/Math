import ALWZ.Results
import ALWZ.Restrict

/-! # The two converse implications noted in ALWZ, Section 5 -/

namespace ALWZ

open Finset
open scoped Classical

/-- An eventual bound for all finite ground sets extends to all widths. -/
private theorem extend_widths {C m : ℕ} (hc : 1 < C)
    (h : ∀ w : ℕ, m ≤ w → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (F : Finset (Finset α)), Width F w → Free F → F.card < C ^ w) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (α : Type) [Fintype α] [DecidableEq α], Bound b α := by
  have cp : 0 < C := by omega
  refine ⟨C ^ (m + 1), Nat.one_le_pow _ _ cp, ?_⟩
  intro α _ _ w F hw hf
  by_cases hz : w = 0
  · subst w
    have sub : F ⊆ {∅} := by
      intro A ha
      exact mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw A ha)))
    simpa only [card_singleton, pow_zero] using (card_le_card sub : F.card ≤ ({∅} : Finset (Finset α)).card)
  · rw [← Nat.pow_mul]
    have hm : m ≤ (m + 1) * w := calc
      m ≤ (m + 1) * 1 := by rw [Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    have hw' : w ≤ (m + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact (h _ hm α F (fun A ha => (hw A ha).trans hw') hf).le

private theorem impossible_failures {γ : Type} [Fintype γ] (P : γ → Prop)
    (h : ∀ c, ¬ P c) : failures P = Fintype.card γ := by
  unfold failures
  rw [filter_true_of_mem (fun c _ => h c), card_univ]

/-- A free family fails on every colouring. -/
theorem finite_of_51 (h : Conjecture51) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (α : Type) [Fintype α] [DecidableEq α], Bound b α := by
  obtain ⟨C, hc, hh⟩ := h
  obtain ⟨m, hm⟩ := hh 1 one_pos
  apply extend_widths (m := m) hc
  intro w hw α _ _ F hF hf
  by_contra! hn
  have allfail : ∀ c, ¬ Original51 F c := by
    intro c hsuccess
    obtain ⟨A, ha, B, hb, D, hd, hflower, _⟩ := (rainbow_iff_original F c).mpr hsuccess
    exact hf ⟨A, ha, B, hb, D, hd, hflower⟩
  have hlt := hm w hw α F hF hn
  have hnz : (Fintype.card (α → Fin 3) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α → Fin 3)).ne'
  rw [impossible_failures _ allfail, div_self hnz] at hlt
  exact (lt_irrefl _ hlt)

/-- A free family fails for every target and every colouring. -/
theorem finite_of_52 (h : Conjecture52) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (α : Type) [Fintype α] [DecidableEq α], Bound b α := by
  obtain ⟨C, hc, hh⟩ := h
  obtain ⟨m, hm⟩ := hh 1 one_pos
  apply extend_widths (m := m) hc
  intro w hw α _ _ F hF hf
  by_contra! hn
  have allfail (T : Finset α) (ht : T ∈ F) : ∀ c, ¬ Original52 F T c := by
    intro c hsuccess
    obtain ⟨A, ha, B, hb, hflower, _⟩ := (marked_iff_original F T c).mpr hsuccess
    exact hf ⟨T, ht, A, ha, B, hb, hflower⟩
  have e : ∑ T ∈ F, failures (Original52 F T) = F.card * Fintype.card (α → Fin 2) := by
    calc
      _ = ∑ _T ∈ F, Fintype.card (α → Fin 2) :=
        sum_congr rfl (fun T ht => impossible_failures _ (allfail T ht))
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
  have hlt := hm w hw α F hF hn
  have hp : 0 < F.card := lt_of_lt_of_le (pow_pos (by omega : 0 < C) w) hn
  have h1 : (F.card : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (Fintype.card (α → Fin 2) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α → Fin 2)).ne'
  rw [e, Nat.cast_mul, div_self (mul_ne_zero h1 h2)] at hlt
  exact (lt_irrefl _ hlt)

/-- Conjecture 5.1 and the classical three-petal theorem are equivalent. -/
theorem iff51 : Conjecture51 ↔ ExactThree :=
  ⟨fun h => exact_of_finite (finite_of_51 h), fun h => (both_of_exact h).1⟩

/-- Conjecture 5.2 and the classical three-petal theorem are equivalent. -/
theorem iff52 : Conjecture52 ↔ ExactThree :=
  ⟨fun h => exact_of_finite (finite_of_52 h), fun h => (both_of_exact h).2⟩

theorem experiments_iff : Conjecture51 ↔ Conjecture52 :=
  iff51.trans iff52.symm

end ALWZ
