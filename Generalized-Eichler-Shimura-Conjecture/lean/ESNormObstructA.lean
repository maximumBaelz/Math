import ESNormPairTransferA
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


def NormRam (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D]
    (v : Place k) (s : P.E) (q : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), (ℓ : 𝓞 k) ∉ v.asIdeal ∧
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra P.E L)
    (_ : Algebra ℚ_[ℓ] L) (_ : FiniteDimensional ℚ_[ℓ] L),
    (¬ Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)) ∧
    ∃ a b : L, a^2 + a*b*algebraMap P.E L s + b^2 = -(q : L)

theorem pair_impossible (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (hU : IsRec (motivic π) v U)
    (w z : (ptV k v).W)
    (hw : w.val ∈ J (ptV k v))
    (hz : z.val ∈ J (ptV k v) ∨ IsFrob (ptV k v).k (ptV k v).P z.val⁻¹)
    {q : ℕ} (hd : (U.ρ z).det = q) (hd' : (U.ρ w).det = 1)
    (htr : (U.ρ z).trace = 0) (htr' : (U.ρ w * U.ρ z).trace = 0)
    {s : P.E} (htrw : (U.ρ w).trace = s) (hs : NormRam P D v s q) :
    U.ρ z * U.ρ w = U.ρ w * U.ρ z := by
  by_contra hnc
  obtain ⟨ℓ,hℓ,away,L, _, _, _, _, _, hns,x,y,hxy⟩ := hs
  have hg := potentially_good_of_nonsplit L hp hb hi M away hns
  have hn := (link.good_iff_motivic ll hb U hU).mp hg
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex,loc,_⟩ := h.2.2.2.1 k
  let _ : NumberField P.E := (ex.form P).1
  have hc := (h.2.1 a ε r ll k).1.1
  let j : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let _ : Algebra L (PadicAlgCl ℓ) := j.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ_[ℓ] L (PadicAlgCl ℓ) :=
    IsScalarTower.of_algebraMap_eq (fun u => (j.commutes u).symm)
  let lam := j.toRingHom.comp (algebraMap P.E L)
  obtain ⟨c⟩ := ex.closure
  obtain ⟨⟨ι,hι⟩,n,t,ht⟩ := (ex.part P 2 ℓ hi).2 lam
  have hrk := ((loc P π hb).2 ℓ lam c n 2 t ht).1.trans hp.1
  subst n
  obtain ⟨⟨V,hV⟩,_,e⟩ := ((loc P π hb).1 v).2.weilDeligne ℓ lam c 2 2 t ht
  have iso := e ι hι V U hV hU
  have att := (hV.resolve_right (fun h => away h.1)).2

  obtain ⟨X,hX⟩ := conj_transfer (k := k) (v := v) (t := t) c iso att hn
  obtain ⟨σ,hσ⟩ := hX w (.inl hw)
  obtain ⟨τ,hτ⟩ := hX z hz
  let A := (t σ).val
  let B := (t τ).val
  obtain ⟨hA,dA,hB,dB,hAB,hne⟩ := transfer_pair ι.toRingHom X _ _ A B hσ hτ
  rw [htrw] at hA
  rw [hd',map_one] at dA
  rw [hd,map_natCast] at dB
  rw [htr,map_zero] at hB
  rw [htr',map_zero] at hAB
  let ιL := algebraMap L (PadicAlgCl ℓ)
  let Y := ιL x • (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) + ιL y • A + B
  refine hns (Span.split_singular L hc M hi t ht Y ?_
    (det_nonzero_comb A B _ _ (hne hnc)) ?_)
  · have hsm (u : L) (Z : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) : ιL u • Z = u • Z := by
      ext i k
      rw [Matrix.smul_apply,Matrix.smul_apply,Algebra.smul_def u,smul_eq_mul]
    unfold Y
    rw [hsm,hsm]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)))
      (Submodule.subset_span ⟨τ,rfl⟩)
  · have he : A.trace = ιL (algebraMap P.E L s) := hA.symm.trans (hι s).symm
    rw [det_linear_comb A B _ _ dA.symm hB.symm hAB.symm,he,←dB]
    have hq := congrArg ιL hxy
    simp only [map_add,map_mul,map_pow,map_neg,map_natCast] at hq
    rw [hq,neg_add_cancel]
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.pair_impossible
