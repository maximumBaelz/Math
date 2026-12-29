import ALWZ.Classical

/-! # Passing from finite ground sets to the uniform theorem -/

namespace ALWZ

open Finset
open scoped Classical

/-- Package a triple as a three-member family with a specified core. -/
private theorem core_of_triple {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {A B D : Finset α} (ha : A ∈ F) (hb : B ∈ F) (hd : D ∈ F)
    (h : Flower A B D) :
    ∃ G ⊆ F, G.card = 3 ∧ ∃ K : Finset α,
      ∀ X ∈ G, ∀ Y ∈ G, X ≠ Y → X ∩ Y = K := by
  obtain ⟨hab, had, hbd, he, he'⟩ := h
  refine ⟨{A, B, D}, ?_, card_eq_three.mpr ⟨A, B, D, hab, had, hbd, rfl⟩,
    A ∩ B, ?_⟩
  · intro X hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd
  · intro X hx Y hy hne
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hne rfl).elim
    · rfl
    · exact he.symm
    · exact inter_comm _ _
    · exact (hne rfl).elim
    · exact he'.symm
    · exact (inter_comm _ _).trans he.symm
    · exact (inter_comm _ _).trans he'.symm
    · exact (hne rfl).elim

/-- Restrict the ground set to the finite union of the family. The subtype
embedding preserves cardinalities, distinctness and pairwise intersections. -/
theorem exact_of_finite
    (h : ∃ b : ℕ, 1 ≤ b ∧ ∀ (α : Type) [Fintype α] [DecidableEq α], Bound b α) :
    ExactThree := by
  obtain ⟨b, hb, hbound⟩ := h
  refine ⟨b, hb, ?_⟩
  intro k α F hunif hlarge
  let S := F.biUnion id
  let e : S ↪ α := Function.Embedding.subtype (· ∈ S)
  let cut : Finset α → Finset S := Finset.subtype (· ∈ S)
  have recover : ∀ A ∈ F, (cut A).map e = A := by
    intro A hA
    exact subtype_map_of_mem (fun x hx => mem_biUnion.mpr ⟨A, hA, hx⟩)
  have hcard : (F.image cut).card = F.card := by
    apply card_image_iff.mpr
    intro A hA B hB he
    exact (recover A hA).symm.trans ((congrArg (Finset.map e) he).trans (recover B hB))
  have lift_mem : ∀ U ∈ F.image cut, U.map e ∈ F := by
    intro U hU
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
    rwa [recover A hA]
  have hw : Width (F.image cut) k := by
    intro U hU
    have hu := hunif (U.map e) (lift_mem U hU)
    rw [card_map] at hu
    exact hu.le
  have htriple : ∃ U ∈ F.image cut, ∃ V ∈ F.image cut, ∃ W ∈ F.image cut,
      Flower U V W := by
    apply Classical.byContradiction
    intro hfree
    exact (not_le_of_gt hlarge) (hcard ▸ hbound S k (F.image cut) hw hfree)
  obtain ⟨U, hU, V, hV, W, hW, huv, huw, hvw, he, he'⟩ := htriple
  refine core_of_triple (lift_mem U hU) (lift_mem V hV) (lift_mem W hW)
    ⟨fun heq => huv (map_injective e heq), fun heq => huw (map_injective e heq),
      fun heq => hvw (map_injective e heq), ?_, ?_⟩
  · simpa only [map_inter] using congrArg (Finset.map e) he
  · simpa only [map_inter] using congrArg (Finset.map e) he'

end ALWZ
