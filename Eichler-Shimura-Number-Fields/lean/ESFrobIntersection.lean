import ESRootPeriod
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 260000
open NumberField MulAction
open scoped Pointwise
namespace NumberFieldES.GoodReduction
variable {K : Type} [Field K] [NumberField K] {v : Place K} {P : PrimeAbove v}

private theorem match_two {J g : Decomp P}
    (h : g ∈ closure (Set.range (fun n : ℕ => J^n))) (x y : AlgebraicClosure K) :
    ∃ m : ℕ, (J^m).val x = g.val x ∧ (J^m).val y = g.val y := by
  let L := FiniteGaloisIntermediateField.adjoin K {x,y}
  have ho : IsOpen (g.val • (L.fixingSubgroup : Set (AbsGal K))) :=
    (IntermediateField.fixingSubgroup_isOpen L.toIntermediateField).smul g.val
  have hv : g.val ∈ g.val • (L.fixingSubgroup : Set (AbsGal K)) :=
    ⟨1,L.fixingSubgroup.one_mem,mul_one _⟩
  obtain ⟨_,⟨τ,hτ,hgt⟩,m,rfl⟩ := mem_closure_iff.mp h _ (ho.preimage continuous_subtype_val) hv
  refine ⟨m,?_⟩
  have he : g.val * τ = (J^m).val := hgt
  have hx : x ∈ L.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K {x,y} (by simp)
  have hy : y ∈ L.toIntermediateField := FiniteGaloisIntermediateField.subset_adjoin K {x,y} (by simp)
  rw [← he]
  change g.val (τ • x) = g.val x ∧ g.val (τ • y) = g.val y
  rw [(mem_fixingSubgroup_iff (AbsGal K)).mp hτ x hx,
    (mem_fixingSubgroup_iff (AbsGal K)).mp hτ y hy]
  exact ⟨rfl,rfl⟩

/-- Every power of a Frobenius lift has the expected residue action. -/
private theorem residue_pow (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ v.asIdeal.absNorm ∈ P.val)
    (x : 𝓞 (AlgebraicClosure K)) (m : ℕ) :
    Ideal.Quotient.mk P.val ((J^m).val • x) =
      Ideal.Quotient.mk P.val (x ^ (v.asIdeal.absNorm ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hJ ((J^m).val • x))
    rw [map_sub,sub_eq_zero] at h
    rw [pow_succ',Subgroup.coe_mul,mul_smul,h,pow_succ,pow_mul,map_pow,ih,← map_pow]

/-- The closed Frobenius subgroup is disjoint from inertia, including its
residue-characteristic component. -/
theorem powers_disjoint (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ v.asIdeal.absNorm ∈ P.val)
    (g : Decomp P) (h : g ∈ closure (Set.range (fun n : ℕ => J^n)))
    (hi : g ∈ (inertiaInclusion P).range) : g = 1 := by
  have hg : g.val ∈ Inertia P := by
    obtain ⟨a,rfl⟩ := hi
    exact a.property
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  let L := FiniteGaloisIntermediateField.adjoin K {x}
  have hx : x ∈ L.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K {x} (by simp)
  let ρ : AbsGal K →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  obtain ⟨z,hz⟩ := residue_detector P (orderOf_pos (ρ J.val))
  obtain ⟨m,e,f⟩ := match_two h x z.val
  have ff : (J^m).val • z = g.val • z := RingOfIntegers.ext f
  have hm : orderOf (ρ J.val) ∣ m := by
    apply hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,← residue_pow J hJ,ff,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hg z)
  have hρ : ρ ((J^m).val) = 1 := by
    rw [Subgroup.coe_pow,map_pow,orderOf_dvd_iff_pow_eq_one.mp hm]
  have hα : algebraMap L (AlgebraicClosure K) (ρ (J^m).val ⟨x,hx⟩) = (J^m).val x :=
    AlgEquiv.restrictNormalHom_apply L.toIntermediateField (J^m).val ⟨x,hx⟩
  rw [hρ,e] at hα
  exact hα.symm
end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.powers_disjoint
