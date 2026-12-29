import AOrderCompact
import AOrderMaximal
import AOrderHilbert
import AOrderDeterminant

/-! From the classical two-prime quaternion classification to the required family.
No existence statement about integral orders or their matrix groups is assumed. -/
set_option autoImplicit false
noncomputable section
namespace Selberg
open QuaternionOrder

/-- Only the existence part of the classification over ℚ is needed.
The real algebra is split, and the two given primes are precisely
the finite places at which the scalar extension is a domain. -/
def TwoPrimeClassification : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime], IsDomain (Extended ℚ_[p] a b) ↔ p = q ∨ p = r) ∧
      Nonempty (Splitting a b)

/-- A choice of rational Hilbert symbol and splitting suffices at each pair. -/
theorem orderFamily_of_symbol {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ram : ∀ (p : ℕ) [Fact p.Prime], IsDomain (Extended ℚ_[p] a b) ↔ p = q ∨ p = r)
    (σ : Splitting a b) : ∃ Γ : Lattice, orderFamily q r Γ := by
  obtain ⟨O, hO⟩ := exists_maximal_order ha hb
  exact ⟨unitMatrices σ O hO.1.1, hq, hr, hne, a, b, ha, hb, ram, O, hO, σ,
    unitMatrices_realizes σ O hO.1.1⟩

theorem order_existence (c : TwoPrimeClassification) : OrderExistence orderFamily := by
  intro q r hq hr hne
  obtain ⟨a, b, ha, hb, ram, ⟨σ⟩⟩ := c q r hq hr hne
  exact orderFamily_of_symbol hq hr hne ha hb ram σ

theorem order_existence_iff : OrderExistence orderFamily ↔ TwoPrimeClassification := by
  refine ⟨?_, order_existence⟩
  intro ex q r hq hr hne
  obtain ⟨_, _, _, _, a, b, ha, hb, ram, _, _, σ, _⟩ := ex q r hq hr hne
  exact ⟨a, b, ha, hb, ram, ⟨σ⟩⟩

theorem order_construction_of_classification (c : TwoPrimeClassification)
    (vol : VolumeInput orderFamily) : Construction orderFamily :=
  order_construction (order_existence c) vol

/-- An alternative, purely arithmetic, statement of the external input.
    The conic z² = a x² + b y² has a real projective point and fails to have
    a local point precisely at the two specified primes. -/
def TwoPrimeConics : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
    ∃ a b : ℚ, ¬ ConicAnisotropic ℝ a b ∧
      ∀ (p : ℕ) [Fact p.Prime], ConicAnisotropic ℚ_[p] a b ↔ p = q ∨ p = r

theorem classification_iff_conics : TwoPrimeClassification ↔ TwoPrimeConics := by
  constructor
  · intro c q r hq hr hne
    obtain ⟨a, b, ha, hb, ram, hσ⟩ := c q r hq hr hne
    exact ⟨a, b, (splitting_iff_real_conic ha hb).mp hσ,
      fun p _ => (domain_iff_conic ℚ_[p] a b).symm.trans (ram p)⟩
  · intro c q r hq hr hne
    obtain ⟨a, b, hreal, hfin⟩ := c q r hq hr hne
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨ha, hb⟩ := conic_nonzero ℚ_[q] a b ((hfin q).mpr (Or.inl rfl))
    exact ⟨a, b, ha, hb, fun p _ => (domain_iff_conic ℚ_[p] a b).trans (hfin p),
      (splitting_iff_real_conic ha hb).mpr hreal⟩

theorem order_existence_of_conics (c : TwoPrimeConics) : OrderExistence orderFamily :=
  order_existence (classification_iff_conics.mpr c)

end Selberg
