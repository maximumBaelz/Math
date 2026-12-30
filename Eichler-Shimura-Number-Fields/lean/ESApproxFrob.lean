import ESCyclic
import ESArithmeticFrobenius

/-!
An arithmetic Frobenius generates the residue action topologically.
Finite collections of residues are first placed in a single finite field.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
open NumberField MulAction
open scoped Pointwise

namespace NumberFieldES.GoodReduction

/-- On each finite set of elements in an algebraic extension of a finite field,
a given automorphism agrees with an iterate of the Frobenius. -/
theorem finite_frob_agreement {k F ι : Type*} [Field k] [Field F] [Finite k]
    [Algebra k F] [Algebra.IsIntegral k F] (σ : Gal(F/k)) (x : ι → F) (s : Finset ι) :
    ∃ m : ℕ, ∀ i ∈ s, σ (x i) = x i ^ (Nat.card k ^ m) := by
  let _ := Fintype.ofFinite k
  let S : Set F := Set.range (fun i : s => x i)
  let E := IntermediateField.adjoin k S
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (S := S) fun y _ => Algebra.IsIntegral.isIntegral y
  have : Finite E := Module.finite_of_finite k
  obtain ⟨m, hm⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2
    (AlgEquiv.restrictNormalHom E σ)
  refine ⟨m.val, ?_⟩
  intro i hi
  let y : E := ⟨x i, IntermediateField.subset_adjoin k S ⟨⟨i, hi⟩, rfl⟩⟩
  have h : (AlgEquiv.restrictNormalHom E σ) y = y ^ (Nat.card k ^ m.val) := by
    rw [← hm, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        Fintype.card_eq_nat_card]
  have h' := congrArg (algebraMap E F) h
  rw [map_pow] at h'
  exact (AlgEquiv.restrictNormalHom_apply E σ y).symm.trans h'

variable {K : Type} [Field K] [NumberField K] {v : Place K} {P : PrimeAbove v}

/-- Arithmetic Frobenius powers match a prescribed decomposition action modulo P
on any finite set of integral elements. -/
theorem approx_frob_finite (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ P.val)
    (g : Decomp P) (s : Finset (𝓞 (AlgebraicClosure K))) :
    ∃ m : ℕ, ∀ x ∈ s, g.val • x - (J.val ^ m) • x ∈ P.val := by
  have := P.property.1
  have := P.property.2
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Ideal.Quotient.field P.val
  have : SMulCommClass (AbsGal K) (𝓞 K) (𝓞 (AlgebraicClosure K)) := by
    constructor
    intro τ x y
    apply RingOfIntegers.ext
    change τ (algebraMap K _ x.val * y.val) = algebraMap K _ x.val * τ y.val
    rw [map_mul, τ.commutes]
  let σ := Ideal.Quotient.stabilizerHom P.val v.asIdeal (AbsGal K) g
  obtain ⟨m, hm⟩ := finite_frob_agreement σ (Ideal.Quotient.mk P.val) s
  refine ⟨m, ?_⟩
  intro x hx
  apply Ideal.Quotient.eq.mp
  refine (hm x hx).trans (Eq.symm ?_)
  change Ideal.Quotient.mk P.val ((J.val ^ m) • x) =
    (Ideal.Quotient.mk P.val x) ^ (Ideal.absNorm v.asIdeal ^ m)
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.mpr (hJ _), map_pow, ih, ← pow_mul, ← pow_succ]


/-- The closure of the nonnegative powers of an arithmetic Frobenius meets
every inertia coset in the decomposition group. -/
theorem approx_frob (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ P.val)
    (g : Decomp P) :
    ∃ h : Decomp P, h ∈ closure (Set.range (fun m : ℕ => J ^ m)) ∧
      ∀ x : 𝓞 (AlgebraicClosure K), g.val • x - h.val • x ∈ P.val := by
  classical
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure K)) := ⊥
  have : DiscreteTopology (𝓞 (AlgebraicClosure K)) := ⟨rfl⟩
  have : ContinuousSMul (AbsGal K) (𝓞 (AlgebraicClosure K)) := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro x
    have he : stabilizer (AbsGal K) x = stabilizer (AbsGal K) x.val := by
      ext τ
      exact ⟨fun e => congrArg (fun z : 𝓞 (AlgebraicClosure K) => z.val) e,
        fun e => RingOfIntegers.ext e⟩
    rw [he]
    exact stabilizer_isOpen_of_isIntegral (K := K) x.val
  let Y := closure (Set.range (fun m : ℕ => J.val ^ m))
  let Z (s : Finset (𝓞 (AlgebraicClosure K))) : Set (AbsGal K) :=
    Y ∩ {h | ∀ x ∈ s, g.val • x - h • x ∈ P.val}
  have hdir : Antitone Z := fun _ _ h _ hh => ⟨hh.1, fun x hx => hh.2 x (h hx)⟩
  have hc (s) : IsClosed (Z s) := by
    apply isClosed_closure.inter
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {z | g.val • x - z ∈ P.val}).preimage
      (show Continuous (fun h : AbsGal K => h • x) from continuous_id.smul continuous_const)
  have hn (s) : (Z s).Nonempty := by
    obtain ⟨m,hm⟩ := approx_frob_finite J hJ g s
    exact ⟨J.val ^ m,subset_closure ⟨m,rfl⟩,hm⟩
  obtain ⟨h,hh⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    hdir.directed_ge hn (fun s => (hc s).isCompact) hc
  have he (x : 𝓞 (AlgebraicClosure K)) : g.val • x - h • x ∈ P.val :=
    (Set.mem_iInter.mp hh {x}).2 x (by simp)
  have hi : h * g.val⁻¹ ∈ Inertia P := by
    intro x
    simpa [mul_smul] using P.val.neg_mem (he (g.val⁻¹ • x))
  have hd : h ∈ Decomp P := by
    simpa using (Decomp P).mul_mem ((Ideal.inertia_le_stabilizer P.val) hi) g.property
  refine ⟨⟨h,hd⟩, ?_, he⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine closure_mono ?_ (show h ∈ Y from (Set.mem_iInter.mp hh ∅).1)
  rintro _ ⟨m,rfl⟩
  exact ⟨J ^ m, ⟨m,rfl⟩, Subgroup.coe_pow _ _ _⟩

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.approx_frob
