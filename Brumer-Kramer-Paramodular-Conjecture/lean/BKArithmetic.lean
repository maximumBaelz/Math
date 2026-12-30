import BKInfinity
import BKExterior

/-!
# The two arithmetic inputs together

This is a specialization in the language of the pinned Challenge. The
automorphic input here is GL(4) data, not a classical Siegel modular form.
The classical packet correspondence and the geometric Rosati argument are
separate steps in the article.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open NumberField Matrix
open AutomorphicTensorProduct (CF)
open MainClauses.AbelianCuspForms (Constituent Pair Rep)
open MainClauses.ArithmeticGeometry.AbelianModularity (Belongs)
open MainClauses.ArithmeticGeometry.FunctorialOperations (IsExteriorPower)
open SectionsAndComplements.Close.FunctorialLifts (IsLift)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData Rec)
open BrumerKramer (ExteriorPole cyclo)

namespace BKRank
attribute [local instance high] nFK

def HasAlternating {ℓ : ℕ} [Fact ℓ.Prime] (t : Rep K ℓ 4) : Prop :=
  ∃ B : Matrix (Fin 4) (Fin 4) (PadicAlgCl ℓ), IsUnit B ∧ Bᵀ = -B ∧
    ∀ g, (t g).valᵀ * B * (t g).val = cyclo ℓ g • B

/-- A single lift for the pair, with its criterion for every constituent. -/
def WithExterior (ε : EpsilonFactorFunction) (rec : Rec) (P : Pair K ℂ) : Prop :=
  ∃ (ψ : Fam K 4) (r : GL (Fin 4) ℂ →* GL (Fin 6) ℂ) (Y : Fam K 6),
    MainClauses.ArithmeticGeometry.Field.Belongs ε rec P ψ ∧ Infinity ψ ∧
    IsExteriorPower 2 r ∧ IsLift r ψ Y ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (t : Rep K ℓ 4),
      Constituent P.A (fun e => ι.symm (P.φ e)) d t →
      (ExteriorPole ε rec Y ↔ HasAlternating t)

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {rec : Rec}

theorem with_exterior (ll : IsLocalLanglandsData a ε rec)
    {π : CF K} {P : Pair K ℂ} (hr : π.rk = 4) (hb : Belongs P π) :
    WithExterior ε rec P := by
  obtain ⟨ψ,hψ,hi⟩ := family_of_belongs ll hr hb
  obtain ⟨r,Y,he,hl,ht⟩ := BrumerKramer.exterior_iff ll hψ
  exact ⟨ψ,r,Y,hψ,hi,he,hl,ht⟩

theorem from_form (ll : IsLocalLanglandsData a ε rec)
    (π : CF K) (hp : TypeFour π) (ht : Rational π) :
    ∃ (P : Pair K ℂ) (d : ℕ), Belongs P π ∧
      (∀ P', Belongs P' π → P.Isogenous P') ∧ P.E = rat ∧ P.Index d ∧
      P.A.EndRank (d ^ 2) ∧ (d = 1 ∨ d = 2) ∧
      topologicalKrullDim P.A.X.left = (2 * d : ℕ) ∧ LocalData P π d ∧
      WithExterior ε rec P := by
  obtain ⟨P,d,hP,hu,hE,_,hd,he,hc,hg,_,_,hl⟩ := from_gln π hp ht
  exact ⟨P,d,hP,hu,hE,hd,he,hc,hg,hl,with_exterior ll hp.1 hP⟩

theorem from_variety (ll : IsLocalLanglandsData a ε rec)
    (P : Pair K ℂ) (d : ℕ) (hE : P.E = rat) (hd : P.Index d)
    (hdpos : 0 < d) (hg : topologicalKrullDim P.A.X.left = (2 * d : ℕ)) :
    (∃! π, Belongs P π ∧ TypeFour π ∧ Rational π ∧ LocalData P π d) ∧
      WithExterior ε rec P := by
  obtain ⟨π,⟨hb,hr,ht,_,hl⟩,hu⟩ := reverse_from_gln P d hE hd hdpos hg
  refine ⟨⟨π,⟨hb,balanced Results.words.1 hr hb.1,ht,hl⟩,?_⟩,with_exterior ll hr hb⟩
  exact fun _ h => hu _ ⟨h.1,h.2.1.1,h.2.2.1,h.1.1,h.2.2.2⟩

end BKRank

#print axioms BKRank.with_exterior
#print axioms BKRank.from_form
#print axioms BKRank.from_variety
