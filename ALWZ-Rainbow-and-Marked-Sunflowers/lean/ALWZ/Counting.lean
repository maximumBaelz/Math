import ALWZ.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ALWZ.Fibres
import ALWZ.Patterns

/-! # Counting by the colouring obtained by painting a member red -/

namespace ALWZ

open Finset
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {r w b : ℕ}
  {F : Finset (Finset α)}

private def paint (red : Fin r) (T : Finset α) (c : α → Fin r) (x : α) :=
  if x ∈ T then red else c x

private def active (red : Fin r) (P : Finset α → (α → Fin r) → Prop)
    (d : α → Fin r) (T : Finset α) : Prop :=
  ∃ c, ¬ P T c ∧ paint red T c = d

omit [Fintype α] in
private theorem red_of_active {red : Fin r} {P : Finset α → (α → Fin r) → Prop}
    {d : α → Fin r} {T : Finset α} (h : active red P d T) :
    ∀ x ∈ T, d x = red := by
  obtain ⟨c, _, rfl⟩ := h
  intro x hx
  simp [paint, hx]

/-- For fixed output and member, the input is determined by its restriction
to that member. -/
private theorem cost (red : Fin r) (P : Finset α → (α → Fin r) → Prop)
    (d : α → Fin r) (T : Finset α) (ht : T.card ≤ w) :
    ((univ.filter fun c => ¬ P T c).filter fun c => paint red T c = d).card ≤
      if active red P d T then r ^ w else 0 := by
  split
  · calc
      _ ≤ (univ : Finset (↥T → Fin r)).card := by
        refine card_le_card_of_injOn (fun c x => c x.val) (fun _ _ => mem_univ _) ?_
        intro c hc e he h
        funext x
        by_cases hx : x ∈ T
        · exact congrFun h ⟨x, hx⟩
        · have heq := (mem_filter.mp hc).2.trans (mem_filter.mp he).2.symm
          simpa [paint, hx] using congrFun heq x
      _ ≤ r ^ w := by
        rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        exact Nat.pow_le_pow_right (Nat.zero_le red.val |>.trans_lt red.isLt) ht
  · rename_i hn
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hc', hcd⟩ := mem_filter.mp hc
    exact hn ⟨c, (mem_filter.mp hc').2, hcd⟩

/-- Count failed pairs by first fixing the painted colouring. -/
private theorem count_painted (red : Fin r) (P : Finset α → (α → Fin r) → Prop)
    (hw : Width F w) (K : ℕ)
    (hK : ∀ d, (F.filter (active red P d)).card ≤ K) :
    ∑ T ∈ F, failures (P T) ≤ K * r ^ w * Fintype.card (α → Fin r) := by
  let E (T : Finset α) (d : α → Fin r) :=
    ((univ.filter fun c => ¬ P T c).filter fun c => paint red T c = d).card
  have split_count (T : Finset α) : failures (P T) = ∑ d, E T d :=
    card_eq_sum_card_fiberwise (f := paint red T) (s := univ.filter fun c => ¬ P T c)
      (t := univ) (fun _ _ => mem_univ _)
  simp_rw [split_count]
  rw [sum_comm]
  calc
    _ ≤ ∑ _d : α → Fin r, K * r ^ w := by
      refine sum_le_sum fun d _ => ?_
      calc
        _ ≤ ∑ T ∈ F, if active red P d T then r ^ w else 0 :=
          sum_le_sum fun T hT => cost red P d T (hw T hT)
        _ = (F.filter (active red P d)).card * r ^ w := by
          rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
        _ ≤ K * r ^ w := Nat.mul_le_mul_right _ (hK d)
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, card_univ, Nat.mul_comm]

attribute [-instance] Fintype.decidableForallFintype in
/-- Finite count for the three-colour experiment. -/
theorem rainbow_count (hb : Bound b α) (hw : Width F w) :
    F.card * failures (Rainbow F) ≤ (6 * b) ^ w * Fintype.card (α → Fin 3) := by
  have h := count_painted (0 : Fin 3) (fun _ => Single F) hw (2 ^ w * b ^ w)
  have hk : ∀ d, (F.filter (active (0 : Fin 3) (fun _ => Single F) d)).card ≤
      2 ^ w * b ^ w := by
    intro d
    by_cases hx : (F.filter (active (0 : Fin 3) (fun _ => Single F) d)).Nonempty
    · obtain ⟨U, hu⟩ := hx
      obtain ⟨huF, c, hno, rfl⟩ := mem_filter.mp hu
      refine le_trans (card_le_card ?_) (single_fibre hb hw U (hw U huF) c hno)
      intro T hT
      obtain ⟨htF, ht⟩ := mem_filter.mp hT
      rw [mem_filter]
      refine ⟨htF, ?_⟩
      intro x hx hxu
      simpa [paint, hxu] using red_of_active ht x hx
    · rw [not_nonempty_iff_eq_empty.mp hx, card_empty]
      exact Nat.zero_le _
  have e : 2 ^ w * b ^ w * 3 ^ w = (6 * b) ^ w := by
    rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_comm (2*b) 3, ← Nat.mul_assoc]
  have he := h hk
  rw [sum_const, Nat.nsmul_eq_mul, e] at he
  exact (Nat.mul_le_mul_left _ (rainbow_merge F)).trans he

attribute [-instance] Fintype.decidableForallFintype in
/-- Finite count for an independently and uniformly marked member.
The numerator is the number of failing pairs, summed over all targets. -/
theorem marked_count (hb : Bound b α) (hw : Width F w) :
    ∑ T ∈ F, failures (Marked F T) ≤ (2 * b) ^ w * Fintype.card (α → Fin 2) := by
  calc
    _ ≤ ∑ T ∈ F, failures (SingleAt F T) :=
      sum_le_sum fun T _ => marked_merge F T
    _ ≤ b ^ w * 2 ^ w * Fintype.card (α → Fin 2) := by
      apply count_painted (0 : Fin 2) (SingleAt F) hw
      intro d
      refine le_trans (card_le_card ?_) (marked_fibre hb hw d)
      intro T hT
      obtain ⟨htF, ht⟩ := mem_filter.mp hT
      rw [mem_filter]
      refine ⟨htF, red_of_active ht, ?_⟩
      obtain ⟨c, hno, rfl⟩ := ht
      rintro ⟨A, ha, B, hb', hf, hproper, hA, hB⟩
      refine hno ⟨A, ha, B, hb', hf, hproper, ?_, ?_⟩
      · intro x hx
        simpa [paint, (mem_sdiff.mp hx).2] using hA x hx
      · intro x hx
        simpa [paint, (mem_sdiff.mp hx).2] using hB x hx
    _ = _ := by rw [← Nat.mul_pow, Nat.mul_comm b 2]

end ALWZ
