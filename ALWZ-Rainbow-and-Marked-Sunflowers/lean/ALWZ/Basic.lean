import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-! # Finite set systems and the two ALWZ coloring experiments -/

namespace ALWZ

open Finset
open scoped Classical

variable {α : Type} [DecidableEq α]

def Flower (A B C : Finset α) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

def Free (F : Finset (Finset α)) : Prop :=
  ¬ ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, Flower A B C

def Width (F : Finset (Finset α)) (w : ℕ) : Prop :=
  ∀ A ∈ F, A.card ≤ w

def Bound (b : ℕ) (α : Type) [DecidableEq α] : Prop :=
  ∀ (w : ℕ) (F : Finset (Finset α)), Width F w → Free F → F.card ≤ b ^ w

def Rainbow (F : Finset (Finset α)) (c : α → Fin 3) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, Flower A B C ∧
    (∀ x ∈ A \ B, c x = 0) ∧ (∀ x ∈ B \ C, c x = 1) ∧ (∀ x ∈ C \ A, c x = 2)

def Marked (F : Finset (Finset α)) (T : Finset α) (c : α → Fin 2) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, Flower T A B ∧ T ∩ A ≠ T ∧
    (∀ x ∈ A \ T, c x = 0) ∧ (∀ x ∈ B \ T, c x = 1)

def Single (F : Finset (Finset α)) (c : α → Fin 3) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, Flower A B C ∧
    (∀ x ∈ A \ B, c x = 0) ∧ (∀ x ∈ B \ C, c x = 0) ∧ (∀ x ∈ C \ A, c x = 0)

def SingleAt (F : Finset (Finset α)) (T : Finset α) (c : α → Fin 2) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, Flower T A B ∧ T ∩ A ≠ T ∧
    (∀ x ∈ A \ T, c x = 0) ∧ (∀ x ∈ B \ T, c x = 0)

noncomputable def failures {γ : Type} [Fintype γ] (P : γ → Prop) : ℕ :=
  (univ.filter fun c => ¬ P c).card

end ALWZ
