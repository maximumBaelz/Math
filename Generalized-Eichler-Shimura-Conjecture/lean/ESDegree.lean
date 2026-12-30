import ESFiniteSupport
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

/-- The index divides every finite splitting degree. -/
theorem splitting_index {E D L : Type} [Field E] [DivisionRing D] [Algebra E D]
    [Field L] [Algebra E L] [FiniteDimensional E L] {n : ℕ} (hn : 0 < n)
    (hD : finrank E D = n^2)
    (e : (L ⊗[E] D) ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    n ∣ finrank E L := by
  let X := Fin n → L
  let m : D →ₐ[E] Module.End L X :=
    ((Matrix.toLinAlgEquiv'.toAlgHom.comp e.toAlgHom).restrictScalars E).comp
      Algebra.TensorProduct.includeRight
  let : Module D X := Module.compHom X m.toRingHom
  have : IsScalarTower E D X := by
    constructor
    intro a u z
    change m (a • u) z = a • m u z
    exact DFunLike.congr_fun (map_smul m.toLinearMap a u) z
  have hdim := Module.finrank_mul_finrank E D X
  have hr : finrank E X = n * finrank E L := by
    rw [← Module.finrank_mul_finrank E L X]
    simp [X, mul_comm]
  rw [hD,hr,pow_two,mul_assoc] at hdim
  exact ⟨finrank D X, Nat.eq_of_mul_eq_mul_left hn hdim.symm⟩

theorem degree_test (h : ExactResult π P d I) (L : Type) [Field L] [Algebra P.E L]
    [FiniteDimensional P.E L] (j : k →+* L) : d ∣ finrank P.E L := by
  let _ : NumberField P.E := h.arithmetic.matched.2.2.1
  obtain ⟨_,_,_,_,idx,_,cases,_,_,hd,_⟩ := h.arithmetic.matched
  obtain ⟨T,dr,hz,alg,M,ha,_⟩ := h.endomorphisms
  have hp : 0 < d := by omega
  obtain ⟨e⟩ := Lie.split_field M L j hp idx hd
  exact splitting_index hp ha.2.1 e

theorem odd_degree (h : ExactResult π P d I) (L : Type) [Field L] [Algebra P.E L]
    [FiniteDimensional P.E L] (j : k →+* L) (ho : Odd (finrank P.E L)) : d = 1 := by
  have hd := degree_test h L j
  have hc := h.arithmetic.matched.2.2.2.2.2.2.1
  rcases hc with h1|h2
  · exact h1
  rw [h2] at hd
  obtain ⟨b,hb⟩ := ho
  obtain ⟨c,hc⟩ := hd
  omega

theorem embeds_centre (h : ExactResult π P d I) (j : k →+* P.E) : d = 1 :=
  odd_degree h P.E j (by simp)

/-- This also gives the local conclusion in the index-one case. -/
theorem index_one_local (hp : ParallelTwo π) (h : ExactResult π P 1 I) :
    LocalData π P 1 I ∧ BadData π P 1 I := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.arithmetic.matched.1
  exact from_bad_places hp h.arithmetic ll link (by simp)

/-- Uniformly choose the matched data first. Check the odd degree
condition on its actual coefficient field. -/
theorem field_alternative (π : CF k) (hp : ParallelTwo π) :
    ∃ P d I, ExactResult π P d I ∧
      ((∃ (L : Type) (_ : Field L) (_ : Algebra P.E L)
        (_ : FiniteDimensional P.E L), Nonempty (k →+* L) ∧ Odd (finrank P.E L)) →
          d = 1 ∧ LocalData π P d I ∧ BadData π P d I) := by
  obtain ⟨P,d,I,h,_⟩ := number_field π hp
  refine ⟨P,d,I,h,?_⟩
  rintro ⟨L,f,g,fd,⟨j⟩,ho⟩
  have hd := odd_degree h L j ho
  subst d
  exact ⟨rfl,index_one_local hp h⟩
end NumberFieldES
#print axioms NumberFieldES.field_alternative
#print axioms NumberFieldES.splitting_index
#print axioms NumberFieldES.odd_degree
#print axioms NumberFieldES.embeds_centre