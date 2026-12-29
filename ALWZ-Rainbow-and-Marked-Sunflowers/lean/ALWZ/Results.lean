import ALWZ.Classical
import ALWZ.Counting
import ALWZ.Limits
import ALWZ.Literal

/-! # The original ALWZ statements, with a uniform high-probability quantifier -/

namespace ALWZ

open Finset
open scoped Classical

/-- A single threshold in the width must work for all finite ground sets and families. -/
def Threshold51 (C : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
  ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
    Width F w → C ^ w ≤ F.card →
    (failures (Original51 F) : ℝ) / Fintype.card (α → Fin 3) < ε

/-- All pairs of a target and a colouring have the same weight.
The target has no colour constraint and the common trace is proper. -/
def Threshold52 (C : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
  ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
    Width F w → C ^ w ≤ F.card →
    ((∑ T ∈ F, failures (Original52 F T) : ℕ) : ℝ) /
      ((F.card : ℝ) * Fintype.card (α → Fin 2)) < ε

def Conjecture51 : Prop := ∃ C : ℕ, 1 < C ∧ Threshold51 C
def Conjecture52 : Prop := ∃ C : ℕ, 1 < C ∧ Threshold52 C

section Finite

variable {α : Type} [Fintype α] [DecidableEq α] {b w : ℕ}
  {F : Finset (Finset α)}

/-- The quantitative rainbow bound in the literal formulation of Conjecture 5.1. -/
theorem count51 (hb : Bound b α) (hw : Width F w) :
    F.card * failures (Original51 F) ≤ (6 * b) ^ w * Fintype.card (α → Fin 3) := by
  have e : Original51 F = Rainbow F := funext fun c => propext (rainbow_iff_original F c).symm
  rw [e]
  exact rainbow_count hb hw

/-- The quantitative marked-set bound in the literal formulation of Conjecture 5.2. -/
theorem count52 (hb : Bound b α) (hw : Width F w) :
    ∑ T ∈ F, failures (Original52 F T) ≤ (2 * b) ^ w * Fintype.card (α → Fin 2) := by
  have e : Original52 F = Marked F :=
    funext fun T => funext fun c => propext (marked_iff_original F T c).symm
  rw [e]
  exact marked_count hb hw

end Finite

/-- Explicit bases sufficing for each experiment. -/
theorem thresholds {b : ℕ} (hb : 1 ≤ b)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α], Bound b α) :
    Threshold51 (12 * b) ∧ Threshold52 (4 * b) := by
  constructor
  · intro ε hε
    obtain ⟨w₀, hw₀⟩ := high_rainbow (a := 6 * b) (by omega) ε hε
    refine ⟨w₀, ?_⟩
    intro w hw α _ _ F hF hn
    exact hw₀ w F.card (Fintype.card (α → Fin 3)) (failures (Original51 F)) hw
      (by simpa only [← Nat.mul_assoc] using hn)
      Fintype.card_pos (count51 (h α) hF)
  · intro ε hε
    obtain ⟨w₀, hw₀⟩ := high_probability (a := 2 * b) (by omega) ε hε
    refine ⟨w₀, ?_⟩
    intro w hw α _ _ F hF hn
    exact hw₀ w F.card (Fintype.card (α → Fin 2)) (∑ T ∈ F, failures (Original52 F T)) hw
      (by simpa only [← Nat.mul_assoc] using hn)
      Fintype.card_pos (count52 (h α) hF)

/-- The only external mathematical input is the classical three-petal theorem. -/
theorem both_of_exact (hexact : ExactThree) : Conjecture51 ∧ Conjecture52 := by
  obtain ⟨b, hb, h⟩ := bound_of_exact hexact
  obtain ⟨h₁, h₂⟩ := thresholds hb (fun α _ _ => h α)
  exact ⟨⟨12*b, by omega, h₁⟩, ⟨4*b, by omega, h₂⟩⟩

end ALWZ
