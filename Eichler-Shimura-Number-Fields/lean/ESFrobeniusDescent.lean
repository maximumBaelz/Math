import Mathlib
/-! A trace proof of semilinear descent. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Module
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent

variable {K L V : Type} [Field K] [CharZero K] [Field L] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Module L V] [SMulCommClass K L V]
    {f : ℕ}

omit [CharZero K] [FiniteDimensional K V] in
/-- A map moving any scalar has zero trace over the base field. -/
theorem trace_zero (T : Module.End K V) (a b : L) (hne : b ≠ a)
    (h : ∀ v : V, T (a • v) = b • T v) : LinearMap.trace K V T = 0 := by
  let A (x : L) : Module.End K V := {
    toFun := (x • ·)
    map_add' := smul_add _
    map_smul' := fun c v => smul_comm c x v |>.symm }
  let S := A (b-a)⁻¹ * T
  have he : T = S * A a - A a * S := by
    ext v
    change T v = (b-a)⁻¹ • T (a • v) - a • ((b-a)⁻¹ • T v)
    rw [h, smul_comm a, ← smul_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
  rw [he, map_sub, LinearMap.trace_mul_comm, sub_self]

/-- The rank of the fixed space times the relative degree is the full rank.
It suffices that each nontrivial power move one scalar. -/
theorem rank_fixed (Φ : Module.End K V) (hf : 0 < f) (hF : Φ ^ f = 1)
    (h : ∀ i : ℕ, 0 < i → i < f → ∃ a b : L, b ≠ a ∧
      ∀ v : V, (Φ ^ i) (a • v) = b • (Φ ^ i) v) :
    finrank K V = f * finrank K (LinearMap.ker (Φ - 1)) := by
  let W := LinearMap.ker (Φ - 1)
  let P : Module.End K V := ∑ i ∈ Finset.range f, Φ ^ i
  have hp : ∀ v : V, P v ∈ W := by
    intro v
    apply LinearMap.mem_ker.mpr
    change ((Φ - 1) * ∑ i ∈ Finset.range f, Φ ^ i) v = 0
    rw [mul_geom_sum, hF, sub_self, LinearMap.zero_apply]
  let π := P.codRestrict W hp
  have he : π ∘ₗ W.subtype = (f : K) • (1 : Module.End K W) := by
    ext v
    have hv : Φ v.val = v.val := sub_eq_zero.mp (LinearMap.mem_ker.mp v.property)
    have hi (i : ℕ) : (Φ^i) v.val = v.val := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, hv]
    change (∑ i ∈ Finset.range f, Φ ^ i : Module.End K V) v.val = (f : K) • v.val
    rw [LinearMap.sum_apply]
    simp only [hi, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have ht : LinearMap.trace K V P = (finrank K V : K) := by
    unfold P
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hf),
        pow_zero, LinearMap.trace_one]
    intro i hi hn
    obtain ⟨a,b,hab,hb⟩ := h i (Nat.pos_of_ne_zero hn) (Finset.mem_range.mp hi)
    exact trace_zero _ a b hab hb
  have ht' : LinearMap.trace K V P = (f : K) * finrank K W := by
    change LinearMap.trace K V (W.subtype ∘ₗ π) = _
    rw [LinearMap.trace_comp_comm',he,map_smul,LinearMap.trace_one,smul_eq_mul]
  exact_mod_cast ht.symm.trans ht'


/-- The finite-order semilinear Frobenius used in cyclic descent. -/
theorem rank_of_semilinear (Φ : Module.End K V) (hf : 0 < f) (hF : Φ ^ f = 1)
    (ψ : L ≃+* L) (hψ : ∀ i : ℕ, 0 < i → i < f → (ψ ^ i) ≠ 1)
    (h : ∀ (a : L) (v : V), Φ (a • v) = ψ a • Φ v) :
    finrank K V = f * finrank K (LinearMap.ker (Φ - 1)) := by
  apply rank_fixed (L := L) Φ hf hF
  intro i hi hif
  have he : ∃ a : L, (ψ^i) a ≠ a := by
    by_contra! H
    exact hψ i hi hif (RingEquiv.ext H)
  obtain ⟨a, ha⟩ := he
  refine ⟨a,_,ha,?_⟩
  clear hif hi ha
  intro v
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_succ' ψ, Module.End.mul_apply, ih, h]; rfl

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.rank_fixed
#print axioms NumberFieldES.PhiDescent.rank_of_semilinear
