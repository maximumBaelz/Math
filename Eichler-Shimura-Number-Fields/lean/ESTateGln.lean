import ESTateFixed
import ESTateUnipotent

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

/-- For every embedding of the centre into an algebraic closure of ℚ_ℓ,
nonzero monodromy provides a nontrivial unipotent on a constituent with
the actual index multiplicity. No semistable model is used. -/
theorem extract {d : ℕ} (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hb : Belongs P π) (hi : P.Index d)
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (hn : (ψ.fin v).N ≠ 0)
    (lam : P.E →+* PadicAlgCl ℓ) :
    ∃ (t : Rep k ℓ 2), Constituent P.A (fun e => lam (P.toImageField e)) d t ∧
      ∃ g : GaloisGroup k, (t g).val ≠ 1 ∧ ((t g).val - 1)^2 = 0 := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  have words := Results.words.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 k
  have hc := (Results.galois_to_automorphic a ε r ll k).1.2.1
  obtain ⟨ι, he⟩ := ((((h.2.2.2.1 k).1.part P d ℓ hi).2 lam).1)
  obtain ⟨m, t, ht, hw⟩ := link.compatible words hc ι.symm
  have hLam (e : P.A.Centre) : lam (P.toImageField e) = ι.symm.symm (P.φ e) := he _
  have ht' : Constituent P.A (fun e => lam (P.toImageField e)) m t := by
    rw [funext hLam]
    exact ht
  obtain ⟨w,hwπ,_⟩ := link.system
  have hmatch := ((h.2.2.1 k).2.2 w π hwπ).2.2 P
  have hm := ((h.1.2 k).rank P w d (hmatch.mpr hb) hi ℓ lam 2 m t ht').2
  subst m
  refine ⟨t, ht', ?_⟩
  obtain ⟨R, hR⟩ := ((words.2.2 ℓ).2 2 t.toMonoidHom t.continuous).restriction v |>.1
  have hR' : IsRestriction (dual t.toMonoidHom) v (dual R) := by
    obtain ⟨j, hj, he'⟩ := hR
    refine ⟨j, hj, fun s g hg => ?_⟩
    exact congrArg (MainClauses.ArithmeticGeometry.inverseTranspose _ _) (he' s g hg)
  obtain ⟨V, hV, hIso⟩ := hw v away (dual R) hR'
  exact global_unipotent hR' hV hIso hn

variable (L : Type) [Field L] [CharZero L] [Algebra P.E L]
  [Algebra ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] L]

theorem nonzero_splits (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hb : Belongs P π) (hi : P.Index 2)
    (M : NumberFieldES.Lie.RationalModel P D) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (hn : (ψ.fin v).N ≠ 0) :
    Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  let : NumberField P.E := ((h.2.2.2.1 k).1.form P).1
  have hc := (h.2.1 a ε r ll k).1.1
  let i : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let : Algebra L (PadicAlgCl ℓ) := i.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[ℓ] L (PadicAlgCl ℓ) :=
    IsScalarTower.of_algebraMap_eq (fun u => (i.commutes u).symm)
  let lam := i.toRingHom.comp (algebraMap P.E L)
  obtain ⟨t, ht, g, hne, hu⟩ := extract ll link hb hi away hn lam
  obtain ⟨x, hx, he⟩ := fixed_vector _ hne hu
  exact split_fixed L hc M hi t ht g hne x hx he

theorem potentially_good_of_nonsplit (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : NumberFieldES.Lie.RationalModel P D)
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (hns : ¬ Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)) :
    PotentiallyGoodAt P.A v := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := Upstream.linked_from_gln hp hb
  apply (link.reduction v).2.mpr
  by_contra hn
  exact hns (nonzero_splits L ll link hb hi M away hn)

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.extract
#print axioms NumberFieldES.TateAction.nonzero_splits
#print axioms NumberFieldES.TateAction.potentially_good_of_nonsplit
