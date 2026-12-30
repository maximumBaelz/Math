import ESCyclic
import ESPrimeTransport

/-!
# The inertia criterion in the ambient Galois group

This translates the condition on all embeddings, including for a
non-Galois extension, into conditions at all prolongations of the primes.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace NumberFieldES.GoodReduction.InertiaData

open NumberField
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K] (A : InertiaData.{0,0} K)
    (L : Extension K) {H : Place K → Type} [∀ v, Group (H v)] (R : ∀ v, AbsGal K →* H v)

omit [NumberField K] in
/-- The full inertia group of an intermediate field consists precisely
of the original inertia elements fixing that field. -/
theorem intermediate_inertia (P : Ideal (𝓞 (AlgebraicClosure K))) (u : L.fixingSubgroup) :
    L.fixingSubgroupEquiv u ∈ P.inertia Gal(AlgebraicClosure K/L) ↔
      u.val ∈ P.inertia (AbsGal K) := by
  rw [Ideal.mem_inertia, Ideal.mem_inertia]
  rfl

private theorem one_conj {G M : Type} [Group G] [Group M] (ρ : G →* M)
    (a b : G) : ρ (a * b * a⁻¹) = 1 ↔ ρ b = 1 := by
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left]

/-- No reduction or class field theory is used in this equivalence. -/
theorem unramified_iff_all_primes
    (hR : ∀ v (g : Inertia (A.prime v)), A.action v g = 1 ↔ R v g.val = 1) :
    A.UnramifiedAfter L ↔
    ∀ (v : Place K) (Q : Ideal (𝓞 (AlgebraicClosure K))), Q.IsMaximal →
      Q.under (𝓞 K) = v.asIdeal →
      ∀ u : L.fixingSubgroup, L.fixingSubgroupEquiv u ∈ Q.inertia Gal(AlgebraicClosure K/L) →
        R v u.val = 1 := by
  rw [A.unramified_iff_conjugates]
  constructor
  · intro hu v Q hQ hq u hgu
    have hP := (A.prime v).property.1
    have hover := (A.prime v).property.2
    obtain ⟨a, he⟩ := NumberFieldES.Potential.primes_conjugate (A.prime v).val Q
      ((Ideal.over_def _ _).symm.trans hq.symm)
    have hm := (intermediate_inertia L Q u).mp hgu
    rw [he, Ideal.inertia_smul] at hm
    obtain ⟨g,hg,hg'⟩ := hm
    change a * g * a⁻¹ = u.val at hg'
    rw [← hg', one_conj]
    apply (hR v ⟨g, hg⟩).mp
    apply hu v a⁻¹
    rw [inv_inv]
    exact hg'.symm ▸ u.property
  · intro hu v a g hg
    let _ : SMulCommClass (AbsGal K) (𝓞 K) (𝓞 (AlgebraicClosure K)) := by
      constructor
      intro σ z w
      apply RingOfIntegers.ext
      change σ (algebraMap K _ z.val * w.val) = algebraMap K _ z.val * σ w.val
      rw [map_mul, AlgEquiv.commutes]
    let Q := a⁻¹ • (A.prime v).val
    have hP := (A.prime v).property.1
    have hover := (A.prime v).property.2
    have hQ : Q.IsMaximal := by
      unfold Q
      rw [Ideal.pointwise_smul_eq_comap]
      infer_instance
    have hq : Q.under (𝓞 K) = v.asIdeal := by
      unfold Q
      rw [Ideal.under_smul, ← Ideal.over_def _ v.asIdeal]
    let u : L.fixingSubgroup := ⟨a⁻¹ * g.val * a, hg⟩
    have hm : u.val ∈ Q.inertia (AbsGal K) := by
      unfold Q
      rw [Ideal.inertia_smul]
      refine ⟨g.val, g.property, ?_⟩
      change a⁻¹ * g.val * (a⁻¹)⁻¹ = a⁻¹ * g.val * a
      rw [inv_inv]
    have h := hu v Q hQ hq u ((intermediate_inertia L Q u).mpr hm)
    apply (hR v g).mpr
    apply (one_conj (R v) a⁻¹ g.val).mp
    rw [inv_inv]
    exact h

end NumberFieldES.GoodReduction.InertiaData

#print axioms NumberFieldES.GoodReduction.InertiaData.unramified_iff_all_primes