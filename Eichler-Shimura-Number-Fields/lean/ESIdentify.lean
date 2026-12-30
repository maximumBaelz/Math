import ESFiniteSupport
import ESWeilDeterminant
import ESOne
import ESTateMonoA
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical
open scoped TensorProduct
open Module
namespace NumberFieldES
open Upstream Conductor
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

variable {d : ℕ} {I : Ideal (𝓞 k)} {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

open AutomorphicRepresentationsGL (plE)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open Ramification (FixedFibre parameter_determinants)
open WeilDeligneTheory (Pt)

private theorem N_cast {x y : Pt} (h : x = y)
    (V : WeilDeligneRep₂ x.k x.P ℂ 2) :
    (h ▸ V : WeilDeligneRep₂ y.k y.P ℂ 2).N = V.N := by
  subst y
  rfl

private theorem N_iso {x : Pt} {K : Type} [Field K]
    {V U : WeilDeligneRep₂ x.k x.P K 2} (h : V.Iso U) : V.N = 0 ↔ U.N = 0 := by
  obtain ⟨X,e,_⟩ := h
  constructor
  · intro h0
    apply X.isUnit.mul_left_inj.mp
    rw [← e,h0,mul_zero,zero_mul]
  · intro h0
    apply X.isUnit.mul_right_inj.mp
    rw [e,h0,mul_zero,zero_mul]

private theorem N_map {x : Pt} {K L : Type} [Field K] [Field L]
    (V : WeilDeligneRep₂ x.k x.P K 2) (i : K →+* L) :
    (V.map i).N = 0 ↔ V.N = 0 := by
  change V.N.map i = 0 ↔ _
  constructor
  · intro h
    ext m n
    apply i.injective
    exact (congrArg (fun A => A m n) h).trans (map_zero i).symm
  · intro h
    simp [h]

/-- All choices of motivic local parameter detect potential good reduction
for this same abelian variety. -/
theorem Upstream.Linked.good_iff_motivic (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hP : Belongs P π) (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2)
    (hr : IsRec (motivic π) v U) : PotentiallyGoodAt P.A v ↔ U.N = 0 := by
  have H := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex, loc, _⟩ := H.2.2.2.1 k
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := ex.complex 2
  obtain ⟨c⟩ := ex.closure
  obtain ⟨d,t,ht,A,hA⟩ := h.onChart ll ι c
  let lam := ι.symm.toRingHom.comp P.E.subtype
  obtain ⟨⟨V,hV⟩,_,e⟩ := ((loc P π hP).1 v).2.weilDeligne 2 lam c 2 d t ht
  have hc := e ι.symm (fun _ => rfl) V U hV hr
  have forms := (Results.words.2.2.2.2.1 a ε r ll k k (RingEquiv.refl k)).1
  obtain ⟨hv, _, M, hM, hE⟩ := forms.places v
  have hv' : plE (RingEquiv.refl k) v = v := by
    apply HeightOneSpectrum.ext
    rw [hv]
    rfl
  have hs := hA.2 v
  unfold WeilDeligneDictionary.ptOf at hM
  rw [hv'] at hs hM
  have hi := hs V M hM hE hV
  have he := N_iso (x := ptV k v) hi
  rw [N_map, N_cast] at he
  have h' := N_iso (x := ptV k v) hc
  rw [N_map] at h'
  exact (h.reduction v).2.trans (he.symm.trans h')

/-- One explicit good-fibre realization for a motivic parameter suffices.
There are no hypotheses here about absolute Galois group extensions,
orders of inertia, determinantal characters, or local Brauer invariants. -/
theorem of_fixed_fibre [NumberField P.E] (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (M : Lie.RationalModel P D) (hw : Trivial π)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hu : IsRec (motivic π) v U)
    (hz : U.N = 0) (fiber : FixedFibre P.E D (ptV k v) U) :
    PrincipalAt P r ψ v ∧ Even (orderAt I v) := by
  have hP := h.matched.1
  have good := (link.good_iff_motivic ll hP U hu).mpr hz
  have hc := fiber.comm_at_two M h.matched.2.2.2.2.1 hp hw hP hu
  refine ⟨link.principal_of_motivic ll hP good U hu hc,?_⟩
  obtain ⟨V,hV,hn,hc',hd⟩ := Untwist.motivic_to_unitary U hu hz
    (fun u w _ _ => hc u w) (parameter_determinants hp hw hP hu).1
  exact form_even_inertia hp V hV (h.exactIdeal.2 v) hn hc' hd

end NumberFieldES
#print axioms NumberFieldES.Upstream.Linked.good_iff_motivic
#print axioms NumberFieldES.of_fixed_fibre