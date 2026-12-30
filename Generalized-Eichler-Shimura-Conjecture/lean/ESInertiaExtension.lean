import ESFrobIntersection
import ESProcyclicSplit
import ESApproxFrob
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open NumberField MulAction
open scoped Pointwise
namespace NumberFieldES.GoodReduction
variable {K : Type} [Field K] [NumberField K] {v : Place K} (P : PrimeAbove v)

theorem compact_pair : CompactSpace (Decomp P) ∧ CompactSpace (Inertia P) := by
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
  have d : IsClosed (Decomp P : Set (AbsGal K)) := by
    have eq : (Decomp P : Set (AbsGal K)) =
        {g | ∀ x : 𝓞 (AlgebraicClosure K), g⁻¹ • x ∈ P.val ↔ x ∈ P.val} := by
      ext g
      change g • P.val = P.val ↔ _
      simp only [Set.mem_ofPred_eq, SetLike.ext_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [eq,Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    exact (isClosed_discrete {z | z ∈ P.val ↔ x ∈ P.val}).preimage
      (show Continuous (fun h : AbsGal K => h⁻¹ • x) from continuous_inv.smul continuous_const)
  have i : IsClosed (Inertia P : Set (AbsGal K)) := by
    change IsClosed {g : AbsGal K | ∀ x : 𝓞 (AlgebraicClosure K), g • x - x ∈ P.val}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => ?_
    exact (isClosed_discrete {z | z - x ∈ P.val}).preimage
      (show Continuous (fun h : AbsGal K => h • x) from continuous_id.smul continuous_const)
  exact ⟨isCompact_iff_compactSpace.mp d.isCompact,isCompact_iff_compactSpace.mp i.isCompact⟩

omit [NumberField K] in
theorem inertia_normal : (inertiaInclusion P).range.Normal := by
  have e : (inertiaInclusion P).range = P.val.inertia (Decomp P) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    · intro a h
      exact ⟨⟨a.val,h⟩,Subtype.ext rfl⟩
  rw [e]
  infer_instance

theorem inertia_embedding : Topology.IsClosedEmbedding (inertiaInclusion P) := by
  have := (compact_pair P).2
  have c : Continuous (inertiaInclusion P) := continuous_subtype_val.subtype_mk _
  exact c.isClosedEmbedding (fun _ _ h => Subtype.ext (congrArg (fun a : Decomp P => a.val) h))

theorem lift_at_prime : ∃ J : Decomp P,
    ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ P.val := by
  have := P.property.1
  have := P.property.2
  obtain ⟨j,hj⟩ := Frobenius.exists_at_prime (K:=K) P.val
  let _ : SMulCommClass (AbsGal K) (𝓞 K) (𝓞 (AlgebraicClosure K)) := by
    constructor
    intro τ x y
    apply RingOfIntegers.ext
    change τ (algebraMap K _ x.val * y.val) = algebraMap K _ x.val * τ y.val
    rw [map_mul, AlgEquiv.commutes]
  have h : IsArithFrobAt (𝓞 K) j P.val := hj
  refine ⟨⟨j,h.mem_stabilizer⟩,?_⟩
  rw [← Ideal.over_def P.val v.asIdeal] at hj
  exact hj

variable {P}
theorem decompose (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ P.val)
    (a : Decomp P) : ∃ h : Decomp P, h ∈ closure (Set.range fun m : ℕ => J^m) ∧
        a*h⁻¹ ∈ (inertiaInclusion P).range := by
  obtain ⟨h,hh,e⟩ := approx_frob J hJ a
  refine ⟨h,hh,⟨(a*h⁻¹).val,?_⟩,Subtype.ext rfl⟩
  intro x
  change (a.val*h.val⁻¹) • x - x ∈ P.val
  simpa [mul_smul] using e (h.val⁻¹ • x)

theorem inertia_extension {Γ : Type} [Group Γ] (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ P.val)
    (T : Inertia P →* Γ) (ho : IsOpen (T.ker : Set (Inertia P)))
    (conj : ∀ a : Decomp P, ∀ x y : Inertia P,
      inertiaInclusion P y = a * inertiaInclusion P x * a⁻¹ → T y = T x) : ExtendsInertia P T := by
  have := (compact_pair P).1
  have := (compact_pair P).2
  exact procyclic_split _ (inertia_embedding P) (inertia_normal P) J
    (decompose J hJ) (powers_disjoint J hJ) T ho conj

end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.inertia_extension
