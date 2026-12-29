import ALWZ.Basic

/-! # The coloring events in the original formulations

A point outside the indicated core cannot belong to two differently
colored petals. This gives the intersection equalities used by the
counting proofs in both directions of the translations below.
-/

namespace ALWZ

open Finset

variable {α : Type} [DecidableEq α]

/-- Three distinct members with the prescribed colors off their triple intersection. -/
def Original51 (F : Finset (Finset α)) (c : α → Fin 3) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    let Y := A ∩ B ∩ C
    (∀ x ∈ A \ Y, c x = 0) ∧ (∀ x ∈ B \ Y, c x = 1) ∧ (∀ x ∈ C \ Y, c x = 2)

/-- Two distinct members with the same proper trace on the distinguished set. -/
def Original52 (F : Finset (Finset α)) (T : Finset α) (c : α → Fin 2) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A ∩ T = B ∩ T ∧ A ∩ T ⊂ T ∧
    (∀ x ∈ A \ T, c x = 0) ∧ (∀ x ∈ B \ T, c x = 1)

private theorem meet_subset {r : ℕ} {c : α → Fin r} {u v : Fin r}
    {A B Y : Finset α} (hne : u ≠ v)
    (ha : ∀ x ∈ A \ Y, c x = u) (hb : ∀ x ∈ B \ Y, c x = v) :
    A ∩ B ⊆ Y := by
  intro x hx
  by_contra hn
  obtain ⟨hA, hB⟩ := mem_inter.mp hx
  exact hne ((ha x (mem_sdiff.mpr ⟨hA, hn⟩)).symm.trans (hb x (mem_sdiff.mpr ⟨hB, hn⟩)))

theorem rainbow_original (F : Finset (Finset α)) (c : α → Fin 3) :
    Rainbow F c → Original51 F c := by
  rintro ⟨A, hA, B, hB, C, hC, ⟨hab, hac, hbc, eac, ebc⟩, ha, hb, hc⟩
  refine ⟨A, hA, B, hB, C, hC, hab, hac, hbc, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    refine ha x (mem_sdiff.mpr ⟨h, fun h' => hn ?_⟩)
    have h₁ : x ∈ A ∩ B := mem_inter.mpr ⟨h, h'⟩
    have h₂ : x ∈ A ∩ C := eac ▸ h₁
    exact mem_inter.mpr ⟨h₁, (mem_inter.mp h₂).2⟩
  · intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    refine hb x (mem_sdiff.mpr ⟨h, fun h' => hn ?_⟩)
    have h₁ : x ∈ B ∩ C := mem_inter.mpr ⟨h, h'⟩
    have h₂ : x ∈ A ∩ B := ebc.symm ▸ h₁
    exact mem_inter.mpr ⟨h₂, h'⟩
  · intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    refine hc x (mem_sdiff.mpr ⟨h, fun h' => hn ?_⟩)
    have h₁ : x ∈ A ∩ C := mem_inter.mpr ⟨h', h⟩
    have h₂ : x ∈ A ∩ B := eac.symm ▸ h₁
    exact mem_inter.mpr ⟨h₂, h⟩

theorem rainbow_iff_original (F : Finset (Finset α)) (c : α → Fin 3) :
    Rainbow F c ↔ Original51 F c := by
  refine ⟨rainbow_original F c, ?_⟩
  rintro ⟨A, hA, B, hB, C, hC, hab, hac, hbc, ha, hb, hc⟩
  let Y := A ∩ B ∩ C
  have ya : Y ⊆ A := fun _ h => (mem_inter.mp (mem_inter.mp h).1).1
  have yb : Y ⊆ B := fun _ h => (mem_inter.mp (mem_inter.mp h).1).2
  have yc : Y ⊆ C := inter_subset_right
  have eab : A ∩ B = Y := le_antisymm (meet_subset (by decide) ha hb) inter_subset_left
  have eac : A ∩ C = Y := le_antisymm (meet_subset (by decide) ha hc) (subset_inter ya yc)
  have ebc : B ∩ C = Y := le_antisymm (meet_subset (by decide) hb hc) (subset_inter yb yc)
  refine ⟨A, hA, B, hB, C, hC,
    ⟨hab, hac, hbc, eab.trans eac.symm, eab.trans ebc.symm⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    exact ha x (mem_sdiff.mpr ⟨h, fun hy => hn (yb hy)⟩)
  · intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    exact hb x (mem_sdiff.mpr ⟨h, fun hy => hn (yc hy)⟩)
  · intro x hx
    obtain ⟨h, hn⟩ := mem_sdiff.mp hx
    exact hc x (mem_sdiff.mpr ⟨h, fun hy => hn (ya hy)⟩)

theorem marked_original (F : Finset (Finset α)) (T : Finset α) (c : α → Fin 2) :
    Marked F T c → Original52 F T c := by
  rintro ⟨A, hA, B, hB, ⟨_, _, hab, e, _⟩, hn, ha, hb⟩
  refine ⟨A, hA, B, hB, hab, ?_, ?_, ha, hb⟩
  · rw [inter_comm A T, inter_comm B T, e]
  · rw [inter_comm A T]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hn⟩

theorem marked_iff_original (F : Finset (Finset α)) (T : Finset α) (c : α → Fin 2) :
    Marked F T c ↔ Original52 F T c := by
  refine ⟨marked_original F T c, ?_⟩
  rintro ⟨A, hA, B, hB, hab, e, hs, ha, hb⟩
  rw [inter_comm A T, inter_comm B T] at e
  rw [inter_comm A T] at hs
  have hn := (Finset.ssubset_iff_subset_ne.mp hs).2
  have hta : T ≠ A := by
    intro h
    exact hn (by rw [← h, inter_self])
  have htb : T ≠ B := by
    intro h
    exact hn (by rw [e, ← h, inter_self])
  have et : T ∩ A = A ∩ B := by
    refine le_antisymm (subset_inter inter_subset_right ?_) ?_
    · rw [e]
      exact inter_subset_right
    · exact subset_inter (meet_subset (by decide) ha hb) inter_subset_left
  exact ⟨A, hA, B, hB, ⟨hta, htb, hab, e, et⟩, hn, ha, hb⟩

end ALWZ
