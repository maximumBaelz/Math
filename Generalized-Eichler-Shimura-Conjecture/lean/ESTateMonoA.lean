import ESTateGln
import ESMain

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open scoped Classical

namespace NumberFieldES.TateAction
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry (dual)
open LocalCorrespondence.LF (deg)
open NumberFieldES.Upstream (Linked inertia_power)
open scoped TensorProduct

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}


open NumberFieldES.Upstream

def RamifiedAt (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D] (ℓ : ℕ)
    [Fact ℓ.Prime] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra P.E L)
    (_ : Algebra ℚ_[ℓ] L) (_ : FiniteDimensional ℚ_[ℓ] L),
    ¬ Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)

theorem good_of_ramified (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : NumberFieldES.Lie.RationalModel P D)
    (ram : RamifiedAt P D ℓ) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) :
    PotentiallyGoodAt P.A v := by
  obtain ⟨L, _, _, _, _, _, hns⟩ := ram
  exact potentially_good_of_nonsplit L hp hb hi M away hns

theorem away_or_away {ℓ' : ℕ} [h' : Fact ℓ'.Prime] (hne : ℓ ≠ ℓ') :
    (ℓ : 𝓞 k) ∉ v.asIdeal ∨ (ℓ' : 𝓞 k) ∉ v.asIdeal := by
  have hc : ℓ.Coprime ℓ' := (Nat.coprime_primes (Fact.out : ℓ.Prime) h'.out).mpr hne
  have h : IsCoprime (ℓ : 𝓞 k) (ℓ' : 𝓞 k) := by
    simpa using (Nat.isCoprime_iff_coprime.mpr hc).map (Int.castRingHom (𝓞 k))
  obtain ⟨a,b,hab⟩ := h
  by_cases h1 : (ℓ : 𝓞 k) ∈ v.asIdeal
  · refine Or.inr fun h2 => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [← hab]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h1) (v.asIdeal.mul_mem_left _ h2)
  · exact Or.inl h1

def TwoCharacteristics (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D] : Prop :=
  ∃ (p q : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime), p ≠ q ∧
    RamifiedAt P D p ∧ RamifiedAt P D q

/-- At two different residue characteristics of ramification,
the monodromy criterion follows without any model hypothesis. -/
theorem monodromy_of_two {d : ℕ} (hp : ParallelTwo π) (h : MatchedData π P d)
    (M : Lie.RationalModel P D) (ram : P.Index 2 → TwoCharacteristics P D) :
    ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2, Linked ε r P π ψ ∧
      HasLocalTest P r ψ ∧
      (d = 2 → ∀ v, PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0) ∧
      ((∃ v, (ψ.fin v).N ≠ 0) → d = 1) := by
  obtain ⟨hP,_,_,_,idx,_,cases,_,_,_⟩ := h
  obtain ⟨a,ε,r,ll,ψ,link,test⟩ := local_test_from_gln hp hP
  have good (h2 : d = 2) (v : Place k) : PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0 := by
    subst d
    obtain ⟨p,q,_,_,hne,h₁,h₂⟩ := ram idx
    have hg := (away_or_away (v := v) hne).elim (good_of_ramified hp hP idx M h₁)
      (good_of_ramified hp hP idx M h₂)
    exact ⟨hg, (link.reduction v).2.mp hg⟩
  refine ⟨a,ε,r,ll,ψ,link,test,good,?_⟩
  rintro ⟨v,hn⟩
  exact cases.resolve_right fun h2 => hn (good h2 v).2

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.monodromy_of_two
