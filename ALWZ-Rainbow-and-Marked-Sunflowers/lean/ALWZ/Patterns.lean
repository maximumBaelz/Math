import ALWZ.Basic
import ALWZ.Compression

/-! # Passing from colored petals to a common color

The witness index records the ordered members, including all membership, flower
and proper-core conditions. The set of required points may be empty.
-/

namespace ALWZ

open Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem merge_patterns {ι : Type} {r : ℕ}
    (D : ι → Finset α) (v : ι → α → Fin r) (red : Fin r)
    (P Q : (α → Fin r) → Prop)
    (hp : ∀ (c : α → Fin r) i, (∀ x ∈ D i, c x = v i x) → P c)
    (hq : ∀ c, Q c → ∃ i, ∀ x ∈ D i, c x = red) :
    failures P ≤ failures Q := by
  unfold failures
  refine le_trans ?_ (le_trans (compress D v red) ?_)
  · apply card_le_card
    intro c hc
    obtain ⟨hu, hbad⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨hu, ?_⟩
    rintro ⟨i, hi⟩
    exact hbad (hp c i hi)
  · apply card_le_card
    intro c hc
    obtain ⟨hu, hbad⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hu, fun h => hbad (hq c h)⟩

/-- Merging the three petal colors can only increase the number of failures. -/
theorem rainbow_merge (F : Finset (Finset α)) :
    failures (Rainbow F) ≤ failures (Single F) := by
  let I := {t : Finset α × Finset α × Finset α //
    t.1 ∈ F ∧ t.2.1 ∈ F ∧ t.2.2 ∈ F ∧ Flower t.1 t.2.1 t.2.2}
  let D : I → Finset α := fun t =>
    (t.val.1 \ t.val.2.1) ∪ (t.val.2.1 \ t.val.2.2) ∪ (t.val.2.2 \ t.val.1)
  let v : I → α → Fin 3 := fun t x =>
    if x ∈ t.val.1 \ t.val.2.1 then 0 else if x ∈ t.val.2.1 \ t.val.2.2 then 1 else 2
  refine merge_patterns D v 0 (Rainbow F) (Single F) ?_ ?_
  · rintro c ⟨⟨A, B, C⟩, hA, hB, hC, hf⟩ h
    change ∀ x ∈ (A \ B) ∪ (B \ C) ∪ (C \ A),
      c x = if x ∈ A \ B then 0 else if x ∈ B \ C then 1 else 2 at h
    refine ⟨A, hA, B, hB, C, hC, hf, ?_, ?_, ?_⟩
    · intro x hx
      exact (h x (mem_union_left _ (mem_union_left _ hx))).trans (ite_eq_left hx)
    · intro x hx
      have hn : x ∉ A \ B := fun hm => (mem_sdiff.mp hm).2 (mem_sdiff.mp hx).1
      rw [h x (mem_union_left _ (mem_union_right _ hx)), ite_eq_right hn, ite_eq_left hx]
    · intro x hx
      have hn : x ∉ A \ B := fun hm => (mem_sdiff.mp hx).2 (mem_sdiff.mp hm).1
      have hn' : x ∉ B \ C := fun hm => (mem_sdiff.mp hm).2 (mem_sdiff.mp hx).1
      rw [h x (mem_union_right _ hx), ite_eq_right hn, ite_eq_right hn']
  · rintro c ⟨A, hA, B, hB, C, hC, hf, ha, hb, hc⟩
    refine ⟨⟨(A, B, C), hA, hB, hC, hf⟩, ?_⟩
    change ∀ x ∈ (A \ B) ∪ (B \ C) ∪ (C \ A), c x = 0
    intro x hx
    rcases mem_union.mp hx with hab | h
    · exact (mem_union.mp hab).elim (ha x) (hb x)
    · exact hc x h

/-- The marked target is fixed throughout the change of colors. -/
theorem marked_merge (F : Finset (Finset α)) (T : Finset α) :
    failures (Marked F T) ≤ failures (SingleAt F T) := by
  let I := {p : Finset α × Finset α //
    p.1 ∈ F ∧ p.2 ∈ F ∧ Flower T p.1 p.2 ∧ T ∩ p.1 ≠ T}
  let D : I → Finset α := fun p => (p.val.1 \ T) ∪ (p.val.2 \ T)
  let v : I → α → Fin 2 := fun p x => if x ∈ p.val.1 \ T then 0 else 1
  refine merge_patterns D v 0 (Marked F T) (SingleAt F T) ?_ ?_
  · rintro c ⟨⟨A, B⟩, hA, hB, hf, hproper⟩ h
    change ∀ x ∈ (A \ T) ∪ (B \ T), c x = if x ∈ A \ T then 0 else 1 at h
    refine ⟨A, hA, B, hB, hf, hproper, ?_, ?_⟩
    · intro x hx
      exact (h x (mem_union_left _ hx)).trans (ite_eq_left hx)
    · intro x hx
      have hn : x ∉ A \ T := by
        intro hm
        have hab : x ∈ A ∩ B := mem_inter.mpr ⟨(mem_sdiff.mp hm).1, (mem_sdiff.mp hx).1⟩
        rw [← hf.2.2.2.2] at hab
        exact (mem_sdiff.mp hm).2 (mem_inter.mp hab).1
      rw [h x (mem_union_right _ hx), ite_eq_right hn]
  · rintro c ⟨A, hA, B, hB, hf, hproper, ha, hb⟩
    refine ⟨⟨(A, B), hA, hB, hf, hproper⟩, ?_⟩
    change ∀ x ∈ (A \ T) ∪ (B \ T), c x = 0
    intro x hx
    exact (mem_union.mp hx).elim (ha x) (hb x)

end ALWZ
