import Mathlib
/-! A nonvanishing Frobenius orbit sum by separation of period eigencharacters. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Module
open scoped Classical
noncomputable section
namespace NumberFieldES.PhiDescent
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- An eigenvector with an eigenvalue distinct from the other summands
cannot cancel, even when those other eigenvalues have repetitions. -/
theorem separated (T : Module.End K V) (a : K) (s : Finset ℕ)
    (x : V) (hx : x ≠ 0) (h : T x = a • x)
    (y : ℕ → V) (hy : ∀ i ∈ s, ∃ b : K, a ≠ b ∧ T (y i) = b • y i) :
    x + ∑ i ∈ s, y i ≠ 0 := by
  induction s using Finset.induction_on generalizing x y with
  | empty => simpa using hx
  | @insert i s hi ih =>
    obtain ⟨b,hab,hb⟩ := hy i (Finset.mem_insert_self _ _)
    let R : Module.End K V := T - b • 1
    have hr (z : V) : R z = T z - b • z := rfl
    have hc (z : V) (c : K) (hz : T z = c • z) : T (R z) = c • R z := by
      rw [hr,map_sub,map_smul,hz,smul_sub,smul_comm b,map_smul,hz]
    have hz : R x ≠ 0 := by
      rw [hr,h,← sub_smul]
      exact smul_ne_zero (sub_ne_zero.mpr hab) hx
    refine fun e => ih (R x) hz (hc _ _ h) (fun j => R (y j)) ?_ ?_
    · intro j hj
      obtain ⟨c,hac,hc'⟩ := hy j (Finset.mem_insert_of_mem hj)
      exact ⟨c,hac,hc _ _ hc'⟩
    · have he := congrArg R e
      rw [Finset.sum_insert hi, map_add, map_add, map_sum, map_zero,
          hr (y i),hb,sub_self,zero_add] at he
      exact he

theorem orbit_fixed (Φ T : Module.End K V) {f : ℕ} (hf : 0 < f)
    (x : V) (hx : x ≠ 0) (hp : (Φ^f) x = x) (a : K) (h : T x = a • x)
    (hs : ∀ i : ℕ, 0 < i → i < f → ∃ b : K, a ≠ b ∧
      T ((Φ ^ i) x) = b • (Φ ^ i) x) :
    (∑ i ∈ Finset.range f, (Φ^i) x) ≠ 0 ∧
    Φ (∑ i ∈ Finset.range f, (Φ^i) x) = ∑ i ∈ Finset.range f, (Φ^i) x := by
  constructor
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hf), pow_zero, Module.End.one_apply]
    apply separated T a _ x hx h
    intro i hi
    exact hs i (Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
  · apply sub_eq_zero.mp
    rw [← LinearMap.sum_apply]
    change ((Φ-1) * ∑ i ∈ Finset.range f, Φ^i) x = 0
    rw [mul_geom_sum,LinearMap.sub_apply,hp,Module.End.one_apply,sub_self]
end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.orbit_fixed
