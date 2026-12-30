import Challenge
import ESCyclic

/-!
# Change of closures on decomposition groups

The Krull topology is detected by fixing a finite basis. This permits a
change of the ambient algebraic closure without a topological assumption on
the comparison isomorphism.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.Wang
open NumberField Filter Topology CharactersWithLocalConditions
open NumberFieldES.GoodReduction (AbsGal Place PrimeAbove Decomp)
open scoped Pointwise

theorem continuous_of_fixes {H K L : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Field K] [Field L] [Algebra K L] (f : H →* Gal(L/K))
    (hf : ∀ z, ∀ᶠ h in 𝓝 (1 : H), f h z = z) : Continuous f := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt,map_one]
  intro s hs
  obtain ⟨E,hE,hsub⟩ := (krullTopology_mem_nhds_one_iff K L s).mp hs
  let b := Module.finBasis K E
  have ht : ∀ᶠ h in 𝓝 (1 : H), ∀ i, f h (b i).val = (b i).val :=
    eventually_all.mpr (fun i => hf _)
  rw [Filter.mem_map]
  filter_upwards [ht] with h hh
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  have he : (f h).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := b.ext hh
  exact fun z hz => DFunLike.congr_fun he ⟨z,hz⟩

variable {k : Fld} {K : Type} [Field K]

theorem chart_change (J : Qb ≃+* AlgebraicClosure K) (e : Gal k ≃* AbsGal K)
    (he : ∀ g z, e g (J z) = J (g.val z)) :
    Continuous e ∧ Continuous e.symm ∧
    ∀ P : Ideal (𝓞 (AlgebraicClosure K)), ∀ g : Gal k,
      g.val ∈ Dec (P.comap (RingOfIntegers.mapRingEquiv J)) ↔
      e g ∈ MulAction.stabilizer (AbsGal K) P := by
  refine ⟨continuous_of_fixes e.toMonoidHom ?_, ?_, ?_⟩
  · intro z
    obtain ⟨w,rfl⟩ := J.surjective z
    have h : ∀ᶠ g : Gal k in 𝓝 1, g.val w = w :=
      ((stabilizer_isOpen_of_isIntegral (K := ℚ) w).preimage continuous_subtype_val).mem_nhds
        (show ((1 : Gal k).val) w = w from rfl)
    filter_upwards [h] with g hg
    exact (he g w).trans (congrArg J hg)
  · have hc : Continuous ((Gal k).subtype.comp e.symm.toMonoidHom) := by
      apply continuous_of_fixes
      intro z
      have h : ∀ᶠ g : AbsGal K in 𝓝 1, g (J z) = J z :=
        (stabilizer_isOpen_of_isIntegral (K := K) (J z)).mem_nhds
          (show (1 : AbsGal K) (J z) = J z from rfl)
      filter_upwards [h] with g hg
      apply J.injective
      change J ((e.symm g).val z) = J z
      rw [← he, e.apply_symm_apply, hg]
    exact hc.subtype_mk (fun g => (e.symm g).property)
  · intro P g
    let j := RingOfIntegers.mapRingEquiv J
    have ht (a : Gal k) (z : Zb) : j (a.val • z) = e a • j z :=
      RingOfIntegers.ext (he a z.val).symm
    have hinv (z : Zb) : j (g.val⁻¹ • z) = (e g)⁻¹ • j z := by
      rw [← map_inv]
      exact ht g⁻¹ z
    change g.val • P.comap j = P.comap j ↔ e g • P = P
    constructor
    · intro h
      ext z
      obtain ⟨w,rfl⟩ := j.surjective z
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hinv]
      change g.val⁻¹ • w ∈ P.comap j ↔ w ∈ P.comap j
      rw [← Ideal.mem_pointwise_smul_iff_inv_smul_mem,h]
    · intro h
      ext z
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, hinv,
          ← Ideal.mem_pointwise_smul_iff_inv_smul_mem,h,Ideal.mem_comap]

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.continuous_of_fixes
#print axioms NumberFieldES.Wang.chart_change