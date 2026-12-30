import Mathlib

/-!
# Newton identities in trace-recursion form

The power sums arise from powers of the degree-one endomorphism.
Adjoining one root gives a recursion for the auxiliary traces; its
specialization at exponent zero identifies the elementary symmetric sums.
This argument works for repeated roots as well.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ESNewton

variable {K : Type*} [Field K]

theorem esymm_cons (s : Multiset K) (x : K) (r : ℕ) :
    (x ::ₘ s).esymm (r+1) = s.esymm (r+1) + x * s.esymm r := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons,
    Multiset.sum_map_mul_left]

def aux (s : Multiset K) : ℕ → ℕ → K
  | 0, _ => 0
  | r+1, i => (s.map (fun z => z^(i+1))).sum * s.esymm r - aux s r (i+1)

theorem aux_cons (s : Multiset K) (x : K) (r i : ℕ) :
    aux (x ::ₘ s) (r+1) i =
      aux s (r+1) i + x * aux s r i + x^(i+1) * s.esymm r := by
  induction r generalizing i with
  | zero => simp [aux, add_comm]
  | succ r ih =>
    have haux (k : ℕ) : aux s (k+1) i =
        (s.map (fun z => z^(i+1))).sum * s.esymm k - aux s k (i+1) := by rw [aux]
    rw [aux, ih, esymm_cons, Multiset.map_cons, Multiset.sum_cons, haux (r+1),
      haux r, pow_succ x (i+1)]
    ring

theorem aux_empty (r i : ℕ) : aux (0 : Multiset K) r i = 0 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [aux, ih]

theorem aux_zero (s : Multiset K) : ∀ r : ℕ, aux s r 0 = (r : K) * s.esymm r := by
  induction s using Multiset.induction_on with
  | empty =>
    rintro (_|r)
    · simp [aux]
    rw [aux_empty, Multiset.esymm_of_card_lt (by simp), mul_zero]
  | cons x s ih =>
    rintro (_|r)
    · simp [aux]
    rw [aux_cons, ih, ih, esymm_cons, Nat.cast_succ, pow_one]
    ring

/-- The Newton recursion determines all the graded traces uniquely. -/
theorem trace_esymm [CharZero K] (s : Multiset K) (t : ℕ → K) (hz : t 0 = 1)
    (T : ℕ → ℕ → K) (h0 : ∀ i, T 0 i = 0) (hr : ∀ r, T r 0 = (r : K) * t r)
    (hstep : ∀ r i, T (r+1) i = (s.map (fun z => z^(i+1))).sum * t r - T r (i+1)) :
    ∀ i, t i = s.esymm i := by
  have h : ∀ r, t r = s.esymm r ∧ ∀ i, T r i = aux s r i := by
    intro r
    induction r with
    | zero => exact ⟨by simpa using hz, h0⟩
    | succ r ih =>
      have hT (i : ℕ) : T (r+1) i = aux s (r+1) i := by
        rw [hstep, ih.1, ih.2, aux]
      refine ⟨?_, hT⟩
      apply mul_left_cancel₀ (show ((r+1 : ℕ) : K) ≠ 0 by exact_mod_cast Nat.succ_ne_zero r)
      rw [← hr, hT, aux_zero]
  exact fun r => (h r).1

end ESNewton
#print axioms ESNewton.trace_esymm
