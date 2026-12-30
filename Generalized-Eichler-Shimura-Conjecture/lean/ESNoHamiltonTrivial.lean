import ESPolarExactB
import ESTateChi
import ESBinaryCommute

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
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
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]


/-- With trivial central character, the determinant equals the multiplier.
A group of binary similitudes satisfying that equality is commutative.
An absolutely irreducible constituent cannot have this property. -/
theorem no_hamilton_trivial (st : RosatiStatement) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (hp : ParallelTwo π) (hω : Trivial π) (hb : Belongs P π) (hi : P.Index 2) :
    ¬ ∃ q : D →+* Quaternion ℝ, Function.Injective q := by
  rintro ⟨q,_⟩
  have h := Results.weights_zero_one_iff_abelian_varieties
  let : NumberField P.E := ((h.2.2.2.1 k).1.form P).1
  let : FiniteDimensional ℚ D := Module.finite_of_finrank_pos (by
    rw [M.rank hi]
    exact Nat.mul_pos (by decide) Module.finrank_pos)
  let lam := (IsAlgClosed.lift : P.E →ₐ[ℚ] PadicAlgCl 2).toRingHom
  obtain ⟨w,hw,_⟩ := link.system
  obtain ⟨hr,_,hm⟩ := (h.2.2.1 k).2.2 w π hw
  obtain ⟨_,_,hT⟩ := hb.2
  obtain ⟨n,d,t,ht,_⟩ := hT 2 lam
  obtain ⟨hn,hd⟩ := (h.1.2 k).rank P w 2 ((hm P).mpr hb) hi 2 lam n d t ht
  have hn' : n = 2 := hn.trans (hr.symm.trans hp.1)
  clear hn
  subst n d
  obtain ⟨J,B,A,hA⟩ := polarized_exact_linked st M ll link hb hi q lam t ht
  have hctr := central_of_positive q B.B B.symm B.positive B.invol B.adjoint
  refine A.exclude hctr (fun g : GaloisGroup k => t g) ht.2.1 ?_
  intro g
  change A.Similitude (t g).val (t g).val.det
  rw [det_chi hω hb lam ht g]
  exact hA g

theorem no_hamilton_of_parallel (st : RosatiStatement) (M : Lie.RationalModel P D)
    (hp : ParallelTwo π) (hω : Trivial π) (hb : Belongs P π) (hi : P.Index 2) :
    ¬ ∃ q : D →+* Quaternion ℝ, Function.Injective q := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := Upstream.linked_from_gln hp hb
  exact no_hamilton_trivial st M ll link hp hω hb hi

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.no_hamilton_trivial
#print axioms NumberFieldES.Definite.no_hamilton_of_parallel
