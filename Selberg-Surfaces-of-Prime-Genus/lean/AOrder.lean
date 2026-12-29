import AOrderReal
import AOrderLocal
import Displacement

/-! The geometric family attached to maximal orders of rational quaternion
algebras ramified at exactly two finite primes. Both inputs in the
trace and displacement arguments are proved here from the order data.
Existence, covolume and spectral transfer are separate results. -/

set_option autoImplicit false
noncomputable section
namespace Selberg
open QuaternionOrder

/-- The real splitting and the exact two-prime ramification condition
specify the quaternion algebra. The choice of maximal order and splitting
may vary, and the full norm-one subgroup is used. -/
def orderFamily : Family := fun q r Γ =>
  q.Prime ∧ r.Prime ∧ q ≠ r ∧
  ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧
    (∀ (p : ℕ) [Fact p.Prime], IsDomain (Extended ℚ_[p] a b) ↔ p = q ∨ p = r) ∧
    ∃ O : Subalgebra ℤ (Rational a b), IsMaximalOrder O ∧
      ∃ σ : Splitting a b, Realizes σ O Γ

/-- Restriction to a selected subfamily is permitted. -/
def OrderModels (Q : Family) : Prop :=
  ∀ (q r : ℕ) (Γ : Lattice), Q q r Γ → orderFamily q r Γ

theorem order_models : OrderModels orderFamily := fun _ _ _ h => h

/-- At the first ramified place the local witness comes from the
same rational unit as the given real matrix, with integral trace. -/
theorem OrderModels.trace {Q : Family} (h : OrderModels Q) : TraceInput Q := by
  intro q r hq Γ hΓ g hg
  obtain ⟨_, _, _, a, b, _, _, ram, O, hO, σ, e⟩ := h q r Γ hΓ
  obtain ⟨u, t, _, hu, _, ht, et⟩ := trace_lift σ hO.1.1 e g hg
  have hd := (ram q).mpr (.inl rfl)
  exact ⟨t, et, ⟨localUnitOfOrder q hd u hu t ht⟩⟩

/-- At the second ramified place the same construction also preserves
projective nontriviality. -/
theorem OrderModels.faithful {Q : Family} (h : OrderModels Q) : FaithfulSecond Q := by
  intro q p hp Γ hΓ g hg z hmove
  obtain ⟨_, _, _, a, b, _, _, ram, O, hO, σ, e⟩ := h q p Γ hΓ
  obtain ⟨u, t, _, hu, eg, ht, et⟩ := trace_lift σ hO.1.1 e g hg
  have hd := (ram p).mpr (.inr rfl)
  exact ⟨t, et, localUnitOfOrder p hd u hu t ht, moving_nonscalar σ u g eg z hmove ℚ_[p]⟩

theorem order_trace : TraceInput orderFamily := order_models.trace

theorem order_faithful : FaithfulSecond orderFamily := order_models.faithful

end Selberg

