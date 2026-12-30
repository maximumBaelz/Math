import BKRank
/-!
# Archimedean parameters in rank four

Temperedness excludes one-dimensional real summands with half-integral
infinitesimal character. Each remaining two-dimensional summand contributes
both signs.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

open NumberField Filter Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open scoped Classical ComplexConjugate

namespace BKRank

attribute [local instance high] nFK
open AutomorphicRepresentationsGL
open SymmetricPowerDeduction (RI)
open MainClauses.ArithmeticGeometry (Words)
open LocalCorrespondence (EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData Rec)

private def Z (a : RI × ℝ) : Multiset ℂ :=
  pz (restrictRealParameterToComplex {a})

private theorem balanced_block (a : RI × ℝ) (ht : a.2 = 0)
    (hz : ∀ z ∈ Z a, z = 1/2 ∨ z = -1/2) :
    a.1.dim = 2 ∧ Z a = {(1/2 : ℂ), -1/2} := by
  obtain ⟨c,x⟩ := a
  change x = 0 at ht
  subst x
  rcases c with ⟨e,t⟩|⟨m,t⟩
  · have h := hz (t * Complex.I) (by simp [Z,pz,restrictRealParameterToComplex])
    rcases h with h|h <;> have h' := congrArg Complex.re h <;> norm_num at h'
  · let u : ℂ := t * Complex.I + ((m : ℕ) : ℂ) / 2
    let v : ℂ := t * Complex.I + -((m : ℕ) : ℂ) / 2
    have he : Z (.inr (m,t),0) = ({u,v} : Multiset ℂ) := by
      simp [u,v,Z,pz,restrictRealParameterToComplex]
    rw [he] at hz ⊢
    refine ⟨rfl, ?_⟩
    have hne : u ≠ v := by
      intro h
      have e : ((m : ℕ) : ℂ) = 0 := by
        dsimp [u,v] at h
        linear_combination h
      exact m.ne_zero (by exact_mod_cast e)
    rcases hz u (by simp) with hu|hu <;> rcases hz v (by simp) with hv|hv
    · exact (hne (hu.trans hv.symm)).elim
    · rw [hu,hv]
    · rw [hu,hv]
      exact Multiset.cons_swap _ _ _
    · exact (hne (hu.trans hv.symm)).elim

private theorem blocks (s : Multiset (RI × ℝ)) (ht : ∀ a ∈ s, a.2 = 0)
    (hz : ∀ z ∈ pz (restrictRealParameterToComplex s), z = 1/2 ∨ z = -1/2) :
    (s.map fun a => a.1.dim).sum = 2 * s.card ∧
    pz (restrictRealParameterToComplex s) = s.card • ({1/2,-1/2} : Multiset ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp [pz,restrictRealParameterToComplex]
  | @cons a s ih =>
    have he : pz (restrictRealParameterToComplex (a ::ₘ s)) =
        Z a + pz (restrictRealParameterToComplex s) := by
      simp [Z,pz,restrictRealParameterToComplex]
    rw [he] at hz ⊢
    obtain ⟨he₁,he₂⟩ := balanced_block a (ht a (by simp))
      (fun z h => hz z (Multiset.mem_add.mpr (Or.inl h)))
    obtain ⟨h₁,h₂⟩ := ih (fun b h => ht b (Multiset.mem_cons_of_mem h))
      (fun z h => hz z (Multiset.mem_add.mpr (Or.inr h)))
    rw [Multiset.map_cons,Multiset.sum_cons,he₁,h₁,he₂,h₂,Multiset.card_cons]
    constructor
    · omega
    · rw [add_smul, one_smul, add_comm]

theorem balanced (words : Words) {π : CF K} (hr : π.rk = 4) (hp : IsWeightOne π) :
    TypeFour π := by
  refine ⟨hr,hp.1,?_⟩
  intro τ
  have hreal : (InfinitePlace.mk τ).IsReal := by
    apply InfinitePlace.isReal_mk_iff.mpr
    ext x
    obtain ⟨q,rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (show Module.finrank ℚ K = 1 from IntermediateField.finrank_bot)).2 x
    simp
  let w : RP K := ⟨_,hreal⟩
  have hrp := (((words.2.2.2.2.1.infinite K π.rk π.f).1 w).1 _).mpr rfl
  have hu : AutomorphicTensorProduct.Unit {π} := by
    intro u hu
    rw [Multiset.mem_singleton.mp hu]
    exact hp.1
  have ht := (words.2.2.2.2.2.2.2 K {π} hu).2.1 w
  have ht' : ∀ a ∈ π.f.parR w, a.2 = 0 := by
    simpa [LocalLanglandsTheory.realParameter] using ht
  have he : π.f.inf τ = pz (restrictRealParameterToComplex (π.f.parR w)) := by
    rw [Cusp.inf, dite_eq_left hreal]
  rw [he]
  obtain ⟨hc,hb⟩ := blocks _ ht' (by rw [← he]; exact hp.2 τ)
  have hdim : ((π.f.parR w).map fun a => a.1.dim).sum = π.rk := by
    obtain ⟨β,a,_,hd,_,ha,_⟩ := hrp
    rw [ha,Multiset.map_map]
    have H := Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk)
    rw [Fintype.card_sigma,Fintype.card_fin] at H
    change (∑ i, (a i).1.dim) = π.rk
    simp_rw [← hd]
    exact H
  rw [hdim] at hc
  rw [hb,show (π.f.parR w).card = 2 by omega,two_smul]
  simp only [Multiset.insert_eq_cons,Multiset.cons_add,Multiset.singleton_add]
  exact congrArg (Multiset.cons (1/2 : ℂ)) (Multiset.cons_swap (-1/2 : ℂ) (1/2 : ℂ) {(-1/2 : ℂ)})



open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (wt)

def Infinity {n} (ψ : Fam K n) : Prop :=
  ∀ τ, Module.finrank ℂ (wt (ψ.inf τ) 1 (-1/2)) = 2 ∧
    Module.finrank ℂ (wt (ψ.inf τ) (-1) (-1/2)) = 2

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

theorem family_of_type_four (forms : Forms)
    (ag : MainClauses.ArithmeticGeometry.AbelGeometry.Forms ε r K)
    {π : CF K} {P : Pair K ℂ} (hp : TypeFour π) (hb : Belongs P π) :
    ∃ ψ : Fam K 4, MainClauses.ArithmeticGeometry.Field.Belongs ε r P ψ ∧ Infinity ψ := by
  obtain ⟨w,hw⟩ := ((forms K).2.1 π).mp hb.1
  obtain ⟨hr,hi,hm⟩ := (forms K).2.2 w π hw
  have hn : w.f.n = 4 := hr.symm.trans hp.1
  let outcome (n : ℕ) := ∃ ψ : Fam K n,
    MainClauses.ArithmeticGeometry.Field.Belongs ε r P ψ ∧ Infinity ψ
  change outcome 4
  rw [← hn]
  obtain ⟨ψ,hψ⟩ := ag.family w
  refine ⟨ψ, (ag.pairs w _ ψ P hψ).mp ((hm P).mpr hb), ?_⟩
  intro τ
  obtain ⟨h₁,h₂⟩ := ag.infinity w _ ψ τ hψ
  have hne : (1 / 2 : ℂ) ≠ -1 / 2 := by norm_num
  rw [h₁,h₂,← hi τ,hp.2.2 τ]
  constructor
  · rw [Multiset.count_cons_self,Multiset.count_cons_self,
      Multiset.count_cons_of_ne hne,Multiset.count_cons_of_ne hne,Multiset.count_zero]
  · rw [Multiset.count_cons_of_ne hne.symm,Multiset.count_cons_of_ne hne.symm,
      Multiset.count_cons_self,Multiset.count_cons_self,Multiset.count_zero]

theorem family_of_belongs (ll : IsLocalLanglandsData a ε r)
    {π : CF K} {P : Pair K ℂ} (hr : π.rk = 4) (hb : Belongs P π) :
    ∃ ψ : Fam K 4, MainClauses.ArithmeticGeometry.Field.Belongs ε r P ψ ∧ Infinity ψ := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  exact family_of_type_four h.2.2.1 (h.2.1 a ε r ll K).1.2.2.2.2
    (balanced Results.words.1 hr hb.1) hb

/-- The rank-four arithmetic converse, now with the full infinitesimal
character, the matched motivic family and the two multiplicities. -/
theorem reverse_complete (ll : IsLocalLanglandsData a ε r)
    (P : Pair K ℂ) (d : ℕ) (hE : P.E = rat) (hd : P.Index d)
    (hdpos : 0 < d) (hg : topologicalKrullDim P.A.X.left = (2 * d : ℕ)) :
    ∃! π, Belongs P π ∧ TypeFour π ∧ Rational π ∧ LocalData P π d ∧
      ∃ ψ : Fam K 4, MainClauses.ArithmeticGeometry.Field.Belongs ε r P ψ ∧ Infinity ψ := by
  obtain ⟨π,⟨hπ,hr,ht,hw,hl⟩,hu⟩ := reverse_from_gln P d hE hd hdpos hg
  exact ⟨π,⟨hπ,balanced Results.words.1 hr hw,ht,hl,family_of_belongs ll hr hπ⟩,
    fun _ h => hu _ ⟨h.1,h.2.1.1,h.2.2.1,h.1.1,h.2.2.2.1⟩⟩

end BKRank
#print axioms BKRank.balanced
#print axioms BKRank.family_of_type_four
#print axioms BKRank.family_of_belongs

#print axioms BKRank.reverse_complete
