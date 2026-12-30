import ESTaylorCombined
/-!
# Rank-two adelic coefficient functions and the automorphic dictionary

Starting with a genuine scalar cuspidal function of level dividing N, the
two double-coset equations determine its Satake multisets. Its closed
translation span supplies a cuspidal representation in the gln dictionary.
We retain the conductor bound at every place, including those above N.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric IsEigen HasLevel FiniteLevel generated)
open RamanujanSelberg (Sat G IsCuspForm HasInfinitesimalCharacter KO finitePlaceEmbedding
  blockScalarDiagonal hecke Unif q)
open scoped Classical
namespace NumberFieldES.Taylor
open NumberFieldES.Conductor
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {θ : Operators N → ℂ}
  {φ : G k 2 → ℂ}

abbrev infinityTwo : Multiset ℂ :=
  (1 / 2 : ℂ) ::ₘ (-1 / 2 : ℂ) ::ₘ (0 : Multiset ℂ)

/-- Passage to the dictionary through the closed translation span of φ.
In particular no representation with prescribed parameters is an input. -/
theorem cusp_of_Sat (hN : N ≠ 0) (hc : IsCuspForm φ) (hf : FiniteLevel φ)
    (hl : ∀ v : Place k, HasLevel v (multiplicity v.asIdeal N) φ)
    (hi : ∀ τ : k →+* ℂ, HasInfinitesimalCharacter τ φ infinityTwo)
    (hs : ∀ v : Good N, ∃ a, Sat v.val φ a ∧
      θ (.inl v) = (√(q v.val) : ℂ) * a.sum ∧ θ (.inr v) = a.prod) :
    ∃ σ : CF k, Matches N θ σ := by
  have D : MainClauses.ArithmeticGeometry.Dict.OverField k :=
    Results.words.2.2.2.2.2.2.2.2.1.2 k
  have hgood : ∀ᶠ v : Place k in cofinite, ¬ v.asIdeal ∣ N := by
    simpa only [eventually_cofinite, not_not] using Ideal.finite_factors hN
  have he : IsEigen φ := by
    filter_upwards [hgood] with v hv
    obtain ⟨a,h,_⟩ := hs ⟨v,hv⟩
    exact ⟨a,h⟩
  have hgen := D.chosen.1.eigenforms (⟨2,by decide,φ,hc⟩ : RamanujanSelberg.Form k)
  let P : CuspidalRep k := ⟨2,by decide,generated φ,⟨φ,hgen.1⟩,hgen.2.2 he⟩
  have hmem : φ ∈ P.forms := ⟨hgen.1,he,hf⟩
  have hinv := D.chosen.1.invariants P
  obtain ⟨A,hA,_⟩ := D.bijection.1 {P}
  obtain ⟨σ,_,hσ,_,_⟩ := Multiset.rel_cons_left.mp ((D.members _ _).mp hA)
  obtain ⟨ρ,hρ,hu,_⟩ := (D.cuspidal P σ).mp hσ
  have heq := D.isobaric {P} {σ} hσ
  have hunit : σ.f.Unitary := by rw [hρ]; exact hu
  refine ⟨σ,⟨by rw [hρ],hunit,?_⟩,?_,?_⟩
  · intro τ
    have h : infinityTwo = P.exponents τ :=
      (hinv.infinite τ _).mp ⟨φ,hmem,hi τ⟩
    exact (show σ.f.inf τ = P.exponents τ by
      simpa only [LocalLanglandsTheory.isobaricInfinityType₂,Isobaric.exponents,
        Multiset.singleton_bind] using heq.exponents τ).trans h.symm
  · intro v
    obtain ⟨a,ha,ht,hs'⟩ := hs v
    have hc' := (hinv.satake v.val a).mp ⟨φ,hmem,ha⟩
    have hi' : GeneralLinearForms.MainStatements₂.Satake {P} v.val a := by
      simpa only [GeneralLinearForms.MainStatements₂.Satake,
        Isobaric.conductor,Isobaric.roots,Multiset.singleton_bind,
        Multiset.map_singleton,Multiset.sum_singleton] using hc'
    rw [((heq.unramified _ _).mp hi').2]
    exact ⟨ht,hs'⟩
  · obtain ⟨I,hI,_⟩ := exact_from_dictionary D σ hunit
    intro v
    refine ⟨orderAt I v,⟨hI.2 v,?_⟩,fun _ hb => exponent_unique hb.1 (hI.2 v)⟩
    rw [hI.order_eq_conductor heq,Isobaric.conductor,Multiset.map_singleton,
      Multiset.sum_singleton]
    exact Nat.sInf_le (show ∃ ψ ∈ P.forms, HasLevel v (multiplicity v.asIdeal N) ψ from
      ⟨φ,hmem,hl v⟩)

private theorem level_zero_invariant {v : Place k} (h : HasLevel v 0 φ) :
    ∀ a ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v a) = φ g := by
  intro a ha
  refine h a ha ?_
  intro i j _
  rw [pow_zero]
  obtain ⟨b,rfl⟩ := ha
  apply Valued.toNormedField.norm_le_one_iff.mpr
  change ((b.val i j : v.adicCompletion k) - (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion k)) i j)
    ∈ v.adicCompletionIntegers k
  apply sub_mem (b.val i j).property
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

private theorem trivial_coset {v : Place k} (h : HasLevel v 0 φ)
    (ϖ : (v.adicCompletion k)ˣ) (g : G k 2) :
    hecke v (blockScalarDiagonal 0 ϖ) φ g = φ g := by
  have ht : blockScalarDiagonal (n := 2) 0 ϖ = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    simp [blockScalarDiagonal,Matrix.one_apply]
  have ho : MulAction.orbit (KO v 2) ((1 : Matrix.GeneralLinearGroup (Fin 2)
      (v.adicCompletion k)) : _ ⧸ KO v 2) = {QuotientGroup.mk 1} := by
    ext y
    rw [MulAction.mem_orbit_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨a,rfl⟩
      change QuotientGroup.mk (a.val * 1) = _
      rw [mul_one]
      apply QuotientGroup.eq.mpr
      simpa only [mul_one] using (KO v 2).inv_mem a.property
    · rintro rfl
      exact ⟨1,one_smul _ _⟩
  rw [ht,hecke,ho,finsum_mem_singleton]
  obtain ⟨a,ha⟩ := QuotientGroup.mk_out_eq_mul (KO v 2) 1
  rw [ha,one_mul]
  exact level_zero_invariant h _ a.property _

private theorem quadratic_pair (a b : ℂ) : ∃ x y : ℂ, a = x+y ∧ b = x*y := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a^2 - 4*b) (by decide : 0 < 2)
  refine ⟨(a+z)/2,(a-z)/2,by ring,?_⟩
  linear_combination hz / 4

/-- In rank two, only the equations for the two generators are needed. -/
theorem sat_of_generators (v : Place k) (h : HasLevel v 0 φ) (t s : ℂ)
    (ht : ∀ ϖ, Unif v ϖ → ∀ g, hecke v (blockScalarDiagonal 1 ϖ) φ g = t * φ g)
    (hs : ∀ ϖ, Unif v ϖ → ∀ g, hecke v (blockScalarDiagonal 2 ϖ) φ g = s * φ g) :
    ∃ a, Sat v φ a ∧ t = (√(q v) : ℂ) * a.sum ∧ s = a.prod := by
  have hq : 0 < q v := by
    have hn : 0 < Ideal.absNorm v.asIdeal :=
      Nat.pos_of_ne_zero (fun hh => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp hh))
    unfold q
    exact_mod_cast hn
  have hq' : (√(q v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  obtain ⟨x,y,hxy,hs'⟩ := quadratic_pair (t / (√(q v) : ℂ)) s
  have ht' : t = (√(q v) : ℂ) * (x+y) := by
    rw [← hxy,mul_div_cancel₀ _ hq']
  refine ⟨x ::ₘ {y},⟨by simp,level_zero_invariant h,?_⟩,by simpa using ht',by simpa using hs'⟩
  intro ϖ hϖ i hi g
  interval_cases i
  · simpa using trivial_coset h ϖ g
  · simpa [ht'] using ht ϖ hϖ g
  · simpa [hs'] using hs ϖ hϖ g

/-- An adelic cusp form with the geometric Hecke equations realizes the
character at level dividing N, with no conductor or representation input. -/
theorem cusp_of_adelic (hN : N ≠ 0) (hc : IsCuspForm φ) (hf : FiniteLevel φ)
    (hl : ∀ v : Place k, HasLevel v (multiplicity v.asIdeal N) φ)
    (hi : ∀ τ : k →+* ℂ, HasInfinitesimalCharacter τ φ infinityTwo)
    (ht : ∀ (v : Good N) ϖ, Unif v.val ϖ → ∀ g,
      hecke v.val (blockScalarDiagonal 1 ϖ) φ g = θ (.inl v) * φ g)
    (hs : ∀ (v : Good N) ϖ, Unif v.val ϖ → ∀ g,
      hecke v.val (blockScalarDiagonal 2 ϖ) φ g = θ (.inr v) * φ g) :
    ∃ σ : CF k, Matches N θ σ := by
  apply cusp_of_Sat hN hc hf hl hi
  intro v
  have hz := hl v.val
  rw [multiplicity_eq_zero_of_not_dvd v.property] at hz
  exact sat_of_generators v.val hz _ _ (ht v) (hs v)

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.sat_of_generators
#print axioms NumberFieldES.Taylor.cusp_of_Sat
#print axioms NumberFieldES.Taylor.cusp_of_adelic
