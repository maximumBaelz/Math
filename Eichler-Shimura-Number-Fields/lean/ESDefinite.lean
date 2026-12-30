import Def05
import ESTateGln

/-!
# An archimedean obstruction to monodromy

All rational positivity and split-pairing inputs are explicit. Neither
the absence of a Hamilton embedding nor monodromy vanishing occurs in
the input data. The unipotent comes from the actual local parameter.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open NumberFieldES.Upstream (Linked)
namespace NumberFieldES.Definite
variable {D : Type} [DivisionRing D] [CharZero D]

/-- The rational trace pairing for the Rosati adjoint J. -/
structure RationalForm (D : Type) [DivisionRing D] [CharZero D] (J : D → D) where
  B : LinearMap.BilinForm ℚ D
  symm : B.IsSymm
  positive : ∀ x, x ≠ 0 → 0 < B x x
  invol : ∀ d, J (J d) = d
  adjoint : ∀ d x y, B (d*x) y = B x (J d*y)

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

/-- A polarization in the split coordinates of the constituent for lam. -/
def PolarizedAt (P : Pair k ℂ) (D : Type) [DivisionRing D] [CharZero D]
    (lam : P.E →+* PadicAlgCl ℓ) : Prop :=
  ∀ t : Rep k ℓ 2, Constituent P.A (fun e => lam (P.toImageField e)) 2 t →
    ∃ (J : D → D) (_ : RationalForm D J) (A : Block D (PadicAlgCl ℓ) J),
      ∀ g : GaloisGroup k, ∃ c, A.Similitude (t g).val c

variable [FiniteDimensional ℚ D]

theorem no_hamilton (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hb : Belongs P π) (hi : P.Index 2)
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (hn : (ψ.fin v).N ≠ 0)
    {lam : P.E →+* PadicAlgCl ℓ} (pol : PolarizedAt P D lam) :
    ¬ ∃ q : D →+* Quaternion ℝ, Function.Injective q := by
  rintro ⟨q,_⟩
  obtain ⟨t,ht,g,hne,hu⟩ := TateAction.extract ll link hb hi away hn lam
  obtain ⟨J,B,A,hA⟩ := pol t ht
  obtain ⟨c,hc⟩ := hA g
  have h := central_of_positive q B.B B.symm B.positive B.invol B.adjoint
  exact hne (A.unipotent_eq_one h hc hu)

theorem potential_of_hamilton (hp : ParallelTwo π) (hb : Belongs P π) (hi : P.Index 2)
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) {lam : P.E →+* PadicAlgCl ℓ}
    (pol : PolarizedAt P D lam) (q : D →+* Quaternion ℝ) : PotentiallyGoodAt P.A v := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := Upstream.linked_from_gln hp hb
  apply (link.reduction v).2.mpr
  by_contra hn
  exact no_hamilton ll link hb hi away hn pol ⟨q,q.injective⟩

end NumberFieldES.Definite

#print axioms NumberFieldES.Definite.no_hamilton
#print axioms NumberFieldES.Definite.potential_of_hamilton

#print axioms NumberFieldES.TateAction.extract
