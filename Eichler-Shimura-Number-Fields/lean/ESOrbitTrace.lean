import Mathlib
/-! Isolation of one conjugate by linear combinations of trace relations. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Module
open scoped Classical
noncomputable section
namespace NumberFieldES.PhiDescent

/-- A scalar-stable additive subgroup containing every weighted sum of
conjugates contains each summand separately. -/
theorem separate_sum {U V R S : Type} [Field U] [Field V] [CommRing R] [AddCommGroup S]
    [Module R S] (l : V →+* R) (T : AddSubgroup S)
    (stable : ∀ a x, x ∈ T → l a • x ∈ T) {ι : Type}
    (e : ι → U →+* V) (he : Function.Injective e) (i : ι) (s : Finset ι)
    (hi : i ∉ s) (x : S) (y : ι → S)
    (ht : ∀ a, l (e i a) • x + ∑ j ∈ s, l (e j a) • y j ∈ T) : x ∈ T := by
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa using ht 1
  | @insert j s hj ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨hij,his⟩ := hi
    have hn : ∃ a, e i a ≠ e j a := by
      by_contra! h
      exact hij (he (RingHom.ext h))
    obtain ⟨a,ha⟩ := hn
    let z (k : ι) := e k a - e j a
    have hb (b : U) (k : ι) (v : S) :
        l (e k (a*b)) • v - l (e j a) • l (e k b) • v =
          l (e k b) • l (z k) • v := by
      simp only [z, map_mul, map_sub, smul_smul, ← sub_smul]
      congr 1
      ring
    have hx : l (z i) • x ∈ T := by
      apply ih his _ (fun k => l (z k) • y k)
      intro b
      have H := T.sub_mem (ht (a*b)) (stable (e j a) _ (ht b))
      rw [smul_add, Finset.smul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib,
          Finset.sum_insert hj] at H
      simp only [hb,show z j = 0 from sub_self _,map_zero,zero_smul,smul_zero,zero_add] at H
      exact H
    have hi' : z i ≠ 0 := sub_ne_zero.mpr ha
    have h := stable (z i)⁻¹ _ hx
    rwa [smul_smul,← map_mul,inv_mul_cancel₀ hi',map_one,one_smul] at h

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.separate_sum
