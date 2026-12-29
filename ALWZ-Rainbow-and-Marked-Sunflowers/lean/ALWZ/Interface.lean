import ALWZ.Equivalence

/-! # Matching the external theorem type

The first proposition is the type printed in independent build receipt
06c1289c06c9. The second uses the explicit binders from FixedBase.lean.
Neither is asserted here. Main.lean supplies the theorem by import.
-/

namespace ALWZ

open scoped Classical

def ReceiptType.{u_1} : Prop :=
  ∀ (r : ℕ),
    3 ≤ r →
      ∃ C,
        1 ≤ C ∧
          ∀ (k : ℕ) (α : Type u_1) (F : Finset (Finset α)),
            (∀ A ∈ F, A.card = k) → C ^ k < F.card → ∃ G ⊆ F, G.card = r ∧ ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

def SourceType.{u} : Prop :=
  ∀ (r : ℕ), 3 ≤ r →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

theorem types_agree.{u} : ReceiptType.{u} = SourceType.{u} := rfl

/-- Lean verifies the use of the complete upstream statement at universe zero. -/
theorem via_upstream (h : ReceiptType.{0}) : Conjecture51 ∧ Conjecture52 :=
  both_of_exact (h 3 (by decide))

end ALWZ
