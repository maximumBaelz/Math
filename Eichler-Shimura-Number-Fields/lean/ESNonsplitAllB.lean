import ESNormCoverB
import ESLocalNormC
import ESHenselNorm
import ESBounds
import ESTateMonoA
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Qb Zb IsFrob)
open WeilDeligneTheory (ptV Pt WeilDeligneRep₂ LocalInertiaGroup)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open NumberFieldES.Conductor (J)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open Ramification
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {ℓ : ℕ} [Fact ℓ.Prime]


open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open AutomorphicRepresentation (Fam)
open Upstream

variable {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}



open ESFrobenius Conductor
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm


open MainClauses.ArithmeticGeometry.Place


/-- Every ramified coefficient place of different residue characteristic
solves all of the local norm tests, including the dyadic tests. -/
theorem cover_of_away (away : NonsplitAway P D v) : NormCover P D v := by
  obtain ⟨ℓ,hℓ,ne,L,F,hz,A,B,H,not_split⟩ := away
  intro p hp hv n c ho hcase _ s ζ hζ he
  refine ⟨ℓ,hℓ,ne,L,F,hz,A,B,H,not_split,?_⟩
  by_cases hd : ℓ ∣ n
  · have hnp : ¬p ∣ n := by
      intro he'
      apply ne
      have h : ℓ = p := by
        rcases ho with ⟨hn,_⟩ | rfl
        · exact ((Nat.prime_dvd_prime_iff_eq hℓ.out hn).mp hd).trans
            ((Nat.prime_dvd_prime_iff_eq hp hn).mp he').symm
        · exact ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).mp
            (hℓ.out.dvd_of_dvd_pow (show ℓ ∣ 2^2 from hd))).trans
            ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (show p ∣ 2^2 from he'))).symm
      rwa [h]
    refine norm_at_divisor (ℓ := ℓ) ho hd ?_ hζ he L
    rcases hcase with ⟨_,hf⟩|⟨rfl,hf⟩
    · exact (hnp hf).elim
    · exact hf.resolve_left hnp
  have hn : 2 < n := by
    rcases ho with ⟨h1,⟨m,hm⟩⟩ | h4
    · have := h1.two_le
      omega
    · omega
  refine norm_away (ℓ := ℓ) hn hd ?_ hζ he L
  rcases hcase with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact hℓ.out.not_dvd_one
  · obtain ⟨p',f,_,hv',hp',he'⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    rw [he']
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq hℓ.out hp').mp (hℓ.out.dvd_of_dvd_pow h)
    exact ne (h'.symm ▸ hv')

theorem by_nonsplit_away {I : Ideal (𝓞 k)} (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π) (away : NonsplitAway P D v) :
    PrincipalAt P r ψ v ∧ Even (orderAt I v) :=
  by_norms hp h M ll link hw (away.good hp h.matched.1 h.matched.2.2.2.2.1 M)
    (cover_of_away away)

theorem by_two_characteristics {I : Ideal (𝓞 k)} (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π) (ram : TwoCharacteristics P D) :
    ∀ v : Place k, PrincipalAt P r ψ v ∧ Even (orderAt I v) := by
  obtain ⟨p,q,pp,pq,hne,h₁,h₂⟩ := ram
  intro v
  apply by_nonsplit_away hp h M ll link hw
  rcases away_or_away (v := v) hne with h' | h'
  · exact ⟨p,pp,h',h₁⟩
  · exact ⟨q,pq,h',h₂⟩

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.cover_of_away
#print axioms NumberFieldES.TateAction.by_nonsplit_away
#print axioms NumberFieldES.TateAction.by_two_characteristics

