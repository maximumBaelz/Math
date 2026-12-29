import ALWZ.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-! # Deterministic bounds for the two single-colour experiments -/

namespace ALWZ

open Finset
open scoped Classical

variable {α : Type} [DecidableEq α] {b w : ℕ} {F : Finset (Finset α)}

/-- Sets in a common trace class have all their differences outside the exposed set. -/
private theorem colour_diff {A B U : Finset α} {c : α → Fin 3}
    (ha : ∀ x ∈ A, x ∉ U → c x = 0) (he : A ∩ U = B ∩ U) :
    ∀ x ∈ A \ B, c x = 0 := by
  intro x hx
  obtain ⟨hxA, hxB⟩ := mem_sdiff.mp hx
  apply ha x hxA
  intro hxU
  have h : x ∈ A ∩ U := mem_inter.mpr ⟨hxA, hxU⟩
  rw [he] at h
  exact hxB (mem_inter.mp h).1

/-- Fix the colouring outside U. In the absence of a single-colour flower,
each trace on U gives a flower-free family. -/
theorem single_fibre (hb : Bound b α) (hw : Width F w) (U : Finset α)
    (hu : U.card ≤ w) (c : α → Fin 3) (hno : ¬ Single F c) :
    (F.filter fun A => ∀ x ∈ A, x ∉ U → c x = 0).card ≤ 2 ^ w * b ^ w := by
  let G := F.filter fun A => ∀ x ∈ A, x ∉ U → c x = 0
  have hmap : ∀ A ∈ G, A ∩ U ∈ U.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_right
  refine (card_le_mul_card_image_of_maps_to (f := fun A => A ∩ U) hmap (b ^ w) ?_).trans ?_
  · intro S _
    apply hb
    · intro A hA
      exact hw A (mem_filter.mp (mem_filter.mp hA).1).1
    · rintro ⟨A, hA, B, hB, C, hC, hf⟩
      obtain ⟨ha, hAS⟩ := mem_filter.mp hA
      obtain ⟨hb', hBS⟩ := mem_filter.mp hB
      obtain ⟨hc, hCS⟩ := mem_filter.mp hC
      obtain ⟨haF, ha0⟩ := mem_filter.mp ha
      obtain ⟨hbF, hb0⟩ := mem_filter.mp hb'
      obtain ⟨hcF, hc0⟩ := mem_filter.mp hc
      exact hno ⟨A, haF, B, hbF, C, hcF, hf,
        colour_diff ha0 (hAS.trans hBS.symm),
        colour_diff hb0 (hBS.trans hCS.symm),
        colour_diff hc0 (hCS.trans hAS.symm)⟩
  · rw [card_powerset, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)

/-- Among two distinct members of a flower at least one strictly contains
the core. This member can be the marked set, also for nonuniform families. -/
theorem marked_fibre (hb : Bound b α) (hw : Width F w) (c : α → Fin 2) :
    (F.filter fun T => (∀ x ∈ T, c x = 0) ∧ ¬ SingleAt F T c).card ≤ b ^ w := by
  apply hb
  · intro A hA
    exact hw A (mem_filter.mp hA).1
  · rintro ⟨A, hA, B, hB, C, hC, hf⟩
    obtain ⟨haF, ha0, hna⟩ := mem_filter.mp hA
    obtain ⟨hbF, hb0, hnb⟩ := mem_filter.mp hB
    obtain ⟨hcF, hc0, _⟩ := mem_filter.mp hC
    by_cases he : A ∩ B = A
    · obtain ⟨hab, hac, hbc, h1, h2⟩ := hf
      have hs : B ∩ A ≠ B := by
        rw [inter_comm, he]
        exact hab
      have hf' : Flower B A C := ⟨hab.symm, hbc, hac,
        (inter_comm B A).trans h2, (inter_comm B A).trans h1⟩
      exact hnb ⟨A, haF, C, hcF, hf', hs,
        fun x hx => ha0 x (mem_sdiff.mp hx).1,
        fun x hx => hc0 x (mem_sdiff.mp hx).1⟩
    · exact hna ⟨B, hbF, C, hcF, hf, he,
        fun x hx => hb0 x (mem_sdiff.mp hx).1,
        fun x hx => hc0 x (mem_sdiff.mp hx).1⟩

end ALWZ
