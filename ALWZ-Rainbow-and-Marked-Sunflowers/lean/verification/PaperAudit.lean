import ALWZ
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! Read the two target propositions without using any ALWZ definitions.
The proof by reflexivity below checks all quantifiers, events and denominators. -/

open Finset
open scoped Classical

namespace PaperAudit

private noncomputable def miss {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℕ :=
  (Finset.univ.filter (fun outcome => ¬ E outcome)).card

def rainbow : Prop :=
  ∃ C : ℕ, 1 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
  ∀ (X : Type) [Fintype X] [DecidableEq X] (F : Finset (Finset X)),
  (∀ A ∈ F, A.card ≤ w) → C ^ w ≤ F.card →
  (miss (fun c : X → Fin 3 =>
    ∃ A ∈ F, ∃ B ∈ F, ∃ D ∈ F, A ≠ B ∧ A ≠ D ∧ B ≠ D ∧
      let Y := A ∩ B ∩ D
      (∀ x ∈ A \ Y, c x = 0) ∧ (∀ x ∈ B \ Y, c x = 1) ∧ (∀ x ∈ D \ Y, c x = 2)) : ℝ)
    / Fintype.card (X → Fin 3) < ε

def marked : Prop :=
  ∃ C : ℕ, 1 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w →
  ∀ (X : Type) [Fintype X] [DecidableEq X] (F : Finset (Finset X)),
  (∀ A ∈ F, A.card ≤ w) → C ^ w ≤ F.card →
  ((∑ T ∈ F, miss (fun c : X → Fin 2 =>
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A ∩ T = B ∩ T ∧ A ∩ T ⊂ T ∧
      (∀ x ∈ A \ T, c x = 0) ∧ (∀ x ∈ B \ T, c x = 1)) : ℕ) : ℝ)
    / ((F.card : ℝ) * Fintype.card (X → Fin 2)) < ε

theorem same51 : rainbow = ALWZ.Conjecture51 := rfl
theorem same52 : marked = ALWZ.Conjecture52 := rfl

open Lean Elab Command

/-- Inspect the stored proof term for direct references, and all transitive axioms. -/
def inspectProof (name : Name) (required : List Name) : CommandElabM Unit := do
  let some (.thmInfo info) := ((← getEnv).setExporting false).find? name
    | throwError "Could not find a theorem named {name}"
  let refs := info.value.getUsedConstants
  for needed in required do
    unless refs.contains needed do
      throwError "{name} has no direct proof reference to {needed}"
  let axs ← collectAxioms name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in axs do
    unless allowed.contains ax do throwError "{name} uses an additional axiom {ax}"
  logInfo m!"PASS {name}  required direct references {required}  transitive axioms {axs}"

run_cmd inspectProof ``ALWZ.via_upstream [``ALWZ.both_of_exact]
run_cmd inspectProof ``ALWZ.both_of_exact [``ALWZ.bound_of_exact, ``ALWZ.thresholds]
run_cmd inspectProof ``ALWZ.thresholds [``ALWZ.count51, ``ALWZ.count52]
run_cmd inspectProof ``ALWZ.iff51 [``ALWZ.both_of_exact]
run_cmd inspectProof ``ALWZ.iff52 [``ALWZ.both_of_exact]

end PaperAudit

