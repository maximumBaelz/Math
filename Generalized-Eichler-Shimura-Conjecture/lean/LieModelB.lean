import LieConstructC
import LieRationalC
import ESSimple

/-! Existence and uniqueness of the pointed rational endomorphism
algebra of an upstream simple abelian variety. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open MainClauses.AbelianCuspForms
namespace NumberFieldES.Lie

variable {K : Type} [Field K] {P : Pair K ℂ} {N : ℕ}

/-- Rationalize the actual integral group of endomorphisms. -/
theorem exists_model (h : P.A.EndRank N) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D) (_ : Algebra P.E D),
      Nonempty (RationalModel P D) :=
  Lattice.exists_of_cancellation h simple_cancellation

namespace RationalModel
variable {D D' : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    [DivisionRing D'] [CharZero D'] [Algebra P.E D']
    (M : RationalModel P D) (M' : RationalModel P D')

omit [CharZero D] in
def integral : IntegralAction P D :=
  ⟨M.emb, M.one, M.add, M.mul, M.ctr⟩

/-- The equivalence is unique among E-algebra equivalences preserving the
given maps from integral endomorphisms. -/
theorem unique (h : P.A.EndRank N) :
    ∃! u : D ≃ₐ[P.E] D', ∀ f, u (M.emb f) = M'.emb f := by
  obtain ⟨ρ, hρ⟩ := IntegralAction.rational M M'.integral h
  have hρ' (f : EndZ P) : ρ (M.emb f) = M'.emb f := hρ f
  have hs : Function.Surjective ρ := by
    intro x
    obtain ⟨n, f, hn, hf⟩ := M'.den x
    refine ⟨(n : P.E)⁻¹ • M.emb f, ?_⟩
    have hs' (c : P.E) (a : D) : ρ (c • a) = c • ρ a :=
      map_smul ρ.toLinearMap c a
    rw [hs', hρ', hf, ← Nat.cast_smul_eq_nsmul P.E, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]
  let u := AlgEquiv.ofBijective ρ ⟨ρ.injective, hs⟩
  have hu (f : EndZ P) : u (M.emb f) = M'.emb f := hρ' f
  refine ⟨u, hu, ?_⟩
  intro v hv
  apply AlgEquiv.ext
  intro x
  obtain ⟨n, f, hn, hf⟩ := M.den x
  have he : n • v x = n • u x := by rw [← map_nsmul, ← map_nsmul, ← hf, hu, hv]
  rw [nsmul_eq_mul, nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) he

end RationalModel
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.exists_model
#print axioms NumberFieldES.Lie.RationalModel.unique