import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-!
# Compression of prescribed colours

At a single coordinate, resetting the requirements of all patterns to the
same colour can only increase the number of colourings that avoid every
pattern. The proof compares the two set differences, so the index type
need not be finite and the supports need not be distinct.
-/

namespace ALWZ

open Finset
open scoped Classical

private noncomputable def patternFailures {α ι : Type} [Fintype α] [DecidableEq α]
    {r : ℕ} (D : ι → Finset α) (v : ι → α → Fin r) : Finset (α → Fin r) :=
  univ.filter (fun c => ¬ ∃ i, ∀ x ∈ D i, c x = v i x)

private theorem compressOne {α ι : Type} [Fintype α] [DecidableEq α] {r : ℕ}
    (D : ι → Finset α) (v : ι → α → Fin r) (red : Fin r) (a : α) :
    (patternFailures D v).card ≤
      (patternFailures D (fun i x => if x = a then red else v i x)).card := by
  let w := fun (i : ι) (x : α) => if x = a then red else v i x
  let S := patternFailures D v
  let T := patternFailures D w
  have hs (c : α → Fin r) : c ∈ S ↔ ¬ ∃ i, ∀ x ∈ D i, c x = v i x := by
    simp only [S, patternFailures, mem_filter, mem_univ, true_and]
  have ht (c : α → Fin r) : c ∈ T ↔ ¬ ∃ i, ∀ x ∈ D i, c x = w i x := by
    simp only [T, patternFailures, mem_filter, mem_univ, true_and]
  -- Resetting coordinate a to red covers all colourings lost from S.
  let reset := fun (c : α → Fin r) (x : α) => if x = a then red else c x
  have cover : S \ T ⊆ (T \ S).image reset := by
    intro c hc
    obtain ⟨hcs, hct⟩ := mem_sdiff.mp hc
    have bad := (hs c).mp hcs
    obtain ⟨i, hi⟩ := not_not.mp (mt (ht c).mpr hct)
    have hai : a ∈ D i := by
      by_contra hn
      apply bad
      refine ⟨i, fun x hx => ?_⟩
      have hxa : x ≠ a := fun e => hn (e ▸ hx)
      simpa only [w, ite_eq_right hxa] using hi x hx
    have hred : c a = red := by simpa [w] using hi a hai
    -- Restoring the old requirement of i gives a preimage in T \ S.
    let d := fun x => if x = a then v i a else c x
    have hdi : ∀ x ∈ D i, d x = v i x := by
      intro x hx
      by_cases hxa : x = a
      · subst x
        simp [d]
      · simpa only [d, w, ite_eq_right hxa] using hi x hx
    have hds : d ∉ S := fun h => (hs d).mp h ⟨i, hdi⟩
    have hda : d a ≠ red := by
      intro e
      apply bad
      refine ⟨i, fun x hx => ?_⟩
      by_cases hxa : x = a
      · subst x
        exact hred.trans (e.symm.trans (hdi a hai))
      · simpa only [d, ite_eq_right hxa] using hdi x hx
    have hdt : d ∈ T := by
      apply (ht d).mpr
      rintro ⟨j, hj⟩
      apply bad
      refine ⟨j, fun x hx => ?_⟩
      by_cases hxa : x = a
      · subst x
        exact (hda (by simpa [w] using hj a hx)).elim
      · simpa only [d, w, ite_eq_right hxa] using hj x hx
    refine mem_image.mpr ⟨d, mem_sdiff.mpr ⟨hdt, hds⟩, ?_⟩
    funext x
    by_cases hxa : x = a
    · subst x
      simp [reset, hred]
    · simp [reset, d, hxa]
  exact card_sdiff_le_card_sdiff_iff.mp ((card_le_card cover).trans card_image_le)

/-- Replacing arbitrary prescribed patterns by all-red patterns on the same
supports weakly increases the number of colourings that avoid all patterns. -/
theorem compress {α ι : Type} [Fintype α] [DecidableEq α] {r : ℕ}
    (D : ι → Finset α) (v : ι → α → Fin r) (red : Fin r) :
    ((Finset.univ : Finset (α → Fin r)).filter
      (fun c => ¬ ∃ i, ∀ x ∈ D i, c x = v i x)).card ≤
    ((Finset.univ : Finset (α → Fin r)).filter
      (fun c => ¬ ∃ i, ∀ x ∈ D i, c x = red)).card := by
  have step (s : Finset α) :
      (patternFailures D v).card ≤
        (patternFailures D (fun i x => if x ∈ s then red else v i x)).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      refine ih.trans ?_
      have e : (fun i x => if x ∈ insert a s then red else v i x) =
          (fun i x => if x = a then red else if x ∈ s then red else v i x) := by
        funext i x
        by_cases hx : x = a <;> simp [hx]
      rw [e]
      exact compressOne D _ red a
  simpa only [patternFailures, mem_univ, ite_true] using step univ

end ALWZ
