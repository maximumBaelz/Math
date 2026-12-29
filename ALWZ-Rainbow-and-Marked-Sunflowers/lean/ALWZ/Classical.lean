import ALWZ.Basic
import Mathlib.Data.Finset.Sum

/-! # Passing from a uniform sunflower theorem to bounded width -/

namespace ALWZ

open Finset
open scoped Classical

/-- The universe-zero specialization of
`OAI.Combinatorics.Sunflower.erdosRadoSunflower` at three petals. -/
def ExactThree : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
    ∃ G ⊆ F, G.card = 3 ∧ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- Enumerate a three-member sunflower with a specified common core. -/
private theorem triple_of_core {α : Type} (F : Finset (Finset α))
    (h : ∃ G ⊆ F, G.card = 3 ∧ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) [d : DecidableEq α] :
    ∃ A ∈ F, ∃ B ∈ F, ∃ D ∈ F, Flower A B D := by
  have hd : d = Classical.typeDecidableEq α := Subsingleton.elim _ _
  subst d
  obtain ⟨G, hG, hcard, K, hK⟩ := h
  obtain ⟨A, B, D, hAB, hAD, hBD, rfl⟩ := card_eq_three.mp hcard
  have ha : A ∈ ({A, B, D} : Finset (Finset α)) := by simp
  have hb : B ∈ ({A, B, D} : Finset (Finset α)) := by simp
  have hd : D ∈ ({A, B, D} : Finset (Finset α)) := by simp
  exact ⟨A, hG ha, B, hG hb, D, hG hd, hAB, hAD, hBD,
    (hK A ha B hb hAB).trans (hK A ha D hd hAD).symm,
    (hK A ha B hb hAB).trans (hK B hb D hd hBD).symm⟩

/-- Padding in a disjoint summand preserves the base. Projection onto the
original summand recovers every set and commutes with intersections. -/
theorem bound_of_exact (h : ExactThree) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (α : Type) [DecidableEq α], Bound b α := by
  obtain ⟨C, hC, hsf⟩ := h
  refine ⟨C, hC, ?_⟩
  intro α inst w F hw hf
  let pad (A : Finset α) := A.disjSum (range (w - A.card))
  have hinj : Function.Injective pad := by
    intro A B he
    simpa only [pad, toLeft_disjSum] using congrArg Finset.toLeft he
  have hunif : ∀ U ∈ F.image pad, U.card = w := by
    intro U hU
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
    simp only [pad, card_disjSum, card_range, Nat.add_sub_of_le (hw A hA)]
  apply le_of_not_gt
  intro hsize
  have hlarge : C ^ w < (F.image pad).card := by
    rwa [card_image_of_injective _ hinj]
  obtain ⟨U, hU, V, hV, W, hW, huv, huw, hvw, he, he'⟩ :=
    triple_of_core _ (hsf w _ _ hunif hlarge)
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hV
  obtain ⟨D, hD, rfl⟩ := mem_image.mp hW
  refine hf ⟨A, hA, B, hB, D, hD, fun e => huv (congrArg pad e),
    fun e => huw (congrArg pad e), fun e => hvw (congrArg pad e), ?_, ?_⟩
  · simpa only [toLeft_inter, pad, toLeft_disjSum] using congrArg Finset.toLeft he
  · simpa only [toLeft_inter, pad, toLeft_disjSum] using congrArg Finset.toLeft he'

end ALWZ
