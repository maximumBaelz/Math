import ESInputs02
import ESResults
import ESRestriction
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
namespace NumberFieldES.Upstream
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

open MainClauses.ArithmeticGeometry (dual IsSemisimple IsIrreducible)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (FormExponent)
open Conductor

private theorem one_ss {G E : Type} [Group G] [Field E]
    (τ : G →* GL (Fin 2) E) (h : IsIrreducible τ) : IsSemisimple τ := by
  intro W hW
  rcases h.2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, ?_, isCompl_top_bot⟩
    intro g w hw
    rw [Submodule.mem_bot] at hw ⊢
    simp [hw]

private theorem one_refl (ψ : Fam k 2) : ψ.Iso ψ := by
  constructor
  · intro v
    exact ⟨1, by simp, fun _ => by simp⟩
  · exact fun τ => ⟨Representation.Equiv.refl _⟩


variable {ℓ : ℕ} [Fact ℓ.Prime] {m e : ℕ}

/-- Any single local restriction works. This does not quantify over
all primes, all embeddings, or all realizations of a constituent. -/
theorem Linked.single (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (ι : PadicAlgCl ℓ ≃+* ℂ) (t : Rep k ℓ 2) 
    (ht : Constituent P.A (fun e => ι.symm (P.φ e)) m t)
    (hv : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (R : Gal((lf v).Kb/(lf v).K) →* GL (Fin 2) (PadicAlgCl ℓ))
    (hR : IsRestriction t.toMonoidHom v R) 
    (hcomm : ∀ x y, R x * R y = R y * R x) : PrincipalAt P r ψ v := by
  have words := Results.words.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 k
  have hc := (Results.galois_to_automorphic a ε r ll k).1.2.1
  obtain ⟨w, _, hw⟩ := h.system
  obtain ⟨D, _, hD⟩ := h.belongs.2
  obtain ⟨d, _, mul, hs⟩ := hD ℓ ι
  have he : m = d := (mul _ _ t ht).2
  subst m
  have H := hs t ht
  have hss := one_ss _ (H.cuspidal.mpr h.belongs.1)
  have hψ := hc ℓ _ ι _ ψ H.geometric.1 hw.1 ((H.matching ψ hw.1).mpr (one_refl _))
  have hw' := words.2.2 ℓ |>.2 _ _ H.geometric.1.continuous
  have hR' : IsRestriction (dual t.toMonoidHom) v (dual R) := by
    obtain ⟨j, hj, he⟩ := hR
    refine ⟨j, hj, fun s g hg => ?_⟩
    exact congrArg (MainClauses.ArithmeticGeometry.inverseTranspose _ _) (he s g hg)
  have hcomm' (a b) : dual R a * dual R b = dual R b * dual R a := by
    change MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R a) *
      MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R b) =
      MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R b) *
      MainClauses.ArithmeticGeometry.inverseTranspose _ _ (R a)
    rw [← map_mul, hcomm, map_mul]

  obtain ⟨V,hV⟩ := hw'.away v (dual R) hR' hv
  have hi := hψ.semisimple hss v V ⟨_, hR', Or.inl ⟨hv,hV⟩⟩
  obtain ⟨hn,hcom⟩ := wd_comm hV hi hcomm'
  exact ⟨(h.reduction v).2.mpr hn, hn, hcom, fun σ iso => not_sc ll σ iso hcom, not_discrete hn hcom⟩

variable [NumberField P.E] {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

def OneFibre (P : Pair k ℂ) [NumberField P.E] (D : Type)
    [DivisionRing D] [CharZero D] [Algebra P.E D] (v : Place k) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : PadicAlgCl ℓ ≃+* ℂ) (m : ℕ) (t : Rep k ℓ 2),
    Constituent P.A (fun e => ι.symm (P.φ e)) m t ∧ (ℓ : 𝓞 k) ∉ v.asIdeal ∧
    ∃ R, IsRestriction t.toMonoidHom v R ∧ CommonModel P.E D t R (Ideal.absNorm v.asIdeal)

/-- One witness for the exceptional place gives both parity and principal
series. Potential good reduction here follows from commutation. -/
theorem Linked.of_one_fibre (hh : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (M : Lie.RationalModel P D) (idx : P.Index 2) (hp : ParallelTwo π)
    (hw : Trivial π) (hP : Belongs P π) (ha : FormExponent π v e) (H : OneFibre P D v) :
    PrincipalAt P r ψ v ∧ Even e := by
  obtain ⟨ℓ, hℓ, ι, m, t, ht, away, R, hR, fibre⟩ := H
  let _ : Fact ℓ.Prime := hℓ
  have h := Results.weights_zero_one_iff_abelian_varieties
  have loc := (h.2.2.2.1 k).2.1
  obtain ⟨c, comp⟩ := lift_all k ℓ t v R hR
  have hdet := ESDeter.det_eq_cyclo ESDeter.finite_chebotarev Frobenius.gln_frobenius
    (h.1.2 k).toCorrespondenceFinite h.2.2.1 hp (ESDeter.trivialCentral_of_isCC hp.2.1 hw)
    hP (ι.symm.toRingHom.comp P.E.subtype) ht
  have step := CommonModel.specialize M idx fibre hdet
  have hr : Module.finrank ℚ D = 4 * Module.finrank ℚ P.E := M.rank idx
  have : FiniteDimensional ℚ D :=
    .of_finrank_pos (by rw [hr]; exact Nat.mul_pos (by decide) Module.finrank_pos)
  have pr := hh.single ll ι t ht away R hR step.comm
  refine ⟨pr, ?_⟩
  refine parity_of_constituent hp (((loc P π hP).1 v).2) ha ι ht away c
    (torsion_all P ℓ ι m t ht v away pr.1 c) ?_ ?_
  · intro g hg b hb
    obtain ⟨x,hx⟩ := comp g hg
    obtain ⟨y,hy⟩ := comp b hb
    have hxy := step.comm x y
    rw [hx, hy] at hxy
    exact (show Commute (t (c.autCongr g)) (t (c.autCongr b)) from hxy).map
      (MainClauses.ArithmeticGeometry.inverseTranspose _ _)
  · have hm : (ptV k v).P.IsMaximal := (ptV k v).max
    refine ESDeter.det_cohomology_of_det_eq_cyclo hdet c ?_
    have he : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 Qb)), ← Ideal.mem_comap]
    change (ℓ : 𝓞 k) ∉ (ptV k v).P.under (𝓞 k)
    rwa [he]


end NumberFieldES.Upstream
#print axioms NumberFieldES.Upstream.Linked.of_one_fibre