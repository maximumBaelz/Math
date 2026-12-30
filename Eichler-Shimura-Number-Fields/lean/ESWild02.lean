import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Finite inertia in dimension two

A finite determinant-one matrix group over a characteristic-zero field.
We do not assume algebraic closedness or classify finite subgroups of SL₂.
-/

namespace ESWild

open Matrix

variable {G Ω : Type*} [Group G] [Field Ω]
    (ρ : G →* Matrix (Fin 2) (Fin 2) Ω) (hρ : Function.Injective ρ)
    (hdet : ∀ x, (ρ x).det = 1)

include hdet in
theorem trace_relation (x : G) :
    ρ x + ρ (x⁻¹) = (ρ x).trace • (1 : Matrix (Fin 2) (Fin 2) Ω) := by
  have ha : ρ (x⁻¹) = (ρ x).adjugate := by
    calc
      _ = ρ (x⁻¹) * (ρ x * (ρ x).adjugate) := by
        rw [Matrix.mul_adjugate, hdet x, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [ha, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

variable [Finite G] [CharZero Ω]

include hρ hdet in
theorem eq_one_of_trace_two {x : G} (ht : (ρ x).trace = 2) : x = 1 := by
  have h : ρ x + ρ (x⁻¹) = 1 + 1 := by
    rw [trace_relation ρ hdet, ht, two_smul]
  have hfix : (ρ x - 1) * ρ x = ρ x - 1 := by
    have h' := congrArg (fun A => A * ρ x) h
    rw [add_mul, ← map_mul ρ (x⁻¹), inv_mul_cancel, map_one, add_mul, one_mul] at h'
    rw [sub_mul, one_mul]
    exact sub_eq_sub_iff_add_eq_add.mpr h'
  have hp : ∀ n : ℕ, (ρ x)^n = (n : Ω) • (ρ x - 1) + 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, add_mul, Matrix.smul_mul, hfix, one_mul,
        Nat.cast_succ, add_smul, one_smul, add_assoc, sub_add_cancel]
  have hz := hp (orderOf x)
  rw [← map_pow, pow_orderOf_eq_one, map_one] at hz
  have hz' : (orderOf x : Ω) • (ρ x - 1) = 0 :=
    add_right_cancel (hz.symm.trans (zero_add _).symm)
  have hn : (orderOf x : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos x).ne'
  apply hρ
  rw [map_one]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_left hn)

include hρ hdet in
theorem fixed_matrix {x : G} {Z : Matrix (Fin 2) (Fin 2) Ω}
    (h : ρ x * Z = Z) : x = 1 ∨ Z = 0 := by
  by_cases hZ : Z = 0
  · exact Or.inr hZ
  left
  apply eq_one_of_trace_two ρ hρ hdet
  apply smul_left_injective Ω hZ
  change (ρ x).trace • Z = (2 : Ω) • Z
  have h' : ρ (x⁻¹) * Z = Z := by
    calc
      _ = ρ (x⁻¹) * (ρ x * Z) := by rw [h]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hh := congrArg (fun A => A * Z) (trace_relation ρ hdet x)
  rw [add_mul, h, h', Matrix.smul_mul, one_mul] at hh
  rw [two_smul]
  exact hh.symm

include hρ hdet in
theorem eq_or_inv_of_commute_of_trace_eq {x y : G} (hc : Commute x y)
    (ht : (ρ x).trace = (ρ y).trace) : x = y ∨ x = y⁻¹ := by
  have htr : ρ x + ρ (x⁻¹) = ρ y + ρ (y⁻¹) := by
    rw [trace_relation ρ hdet x, trace_relation ρ hdet y, ht]
  have hprod : ρ x * (ρ x - ρ (y⁻¹)) = ρ y * (ρ x - ρ (y⁻¹)) := by
    have h := congrArg (fun A => ρ x * A) htr
    rw [mul_add, ← map_mul ρ x (x⁻¹), mul_inv_cancel, map_one, mul_add,
      ← map_mul ρ x y, hc.eq, map_mul] at h
    rw [mul_sub, mul_sub, ← map_mul ρ y (y⁻¹), mul_inv_cancel, map_one]
    exact sub_eq_sub_iff_add_eq_add.mpr h
  have hfix : ρ (y⁻¹ * x) * (ρ x - ρ (y⁻¹)) = ρ x - ρ (y⁻¹) := by
    rw [map_mul, mul_assoc, hprod, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rcases fixed_matrix ρ hρ hdet hfix with h | h
  · exact Or.inl (inv_mul_eq_one.mp h).symm
  · exact Or.inr (hρ (sub_eq_zero.mp h))

open scoped IsMulCommutative in
include hρ hdet in
/-- An abelian finite subgroup embeds in the residue field of the commutative
subalgebra that it generates. The determinant-one condition makes every
nonidentity element have trace different from two. -/
theorem cyclic_of_commuting (hc : ∀ x y : G, x * y = y * x) : IsCyclic G := by
  have hcom : (Set.range ρ).Pairwise Commute := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    show ρ x * ρ y = ρ y * ρ x
    rw [← map_mul, ← map_mul, hc]
  let S := Algebra.adjoin Ω (Set.range ρ)
  have hS : IsMulCommutative S := Algebra.isMulCommutative_adjoin Ω hcom
  let f : G →* S :=
    { toFun := fun x => ⟨ρ x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one ρ)
      map_mul' := fun a b => Subtype.ext (map_mul ρ a b) }
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  let π := Ideal.Quotient.mk M
  let _ : Field (S ⧸ M) := Ideal.Quotient.field M
  let χ := π.toMonoidHom.comp f
  apply isCyclic_of_injective_ringHom (R := S ⧸ M) χ
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  change χ x = 1 at hx
  have hinv : χ (x⁻¹) = 1 := by
    have h := map_mul χ x (x⁻¹)
    rwa [mul_inv_cancel, map_one, hx, one_mul, eq_comm] at h
  have ht : f x + f (x⁻¹) = algebraMap Ω S (ρ x).trace := by
    apply Subtype.ext
    rw [Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]
    exact trace_relation ρ hdet x
  have h : (π.comp (algebraMap Ω S)) (ρ x).trace = (π.comp (algebraMap Ω S)) 2 := by
    rw [RingHom.comp_apply, ← ht, map_add, map_ofNat]
    change χ x + χ (x⁻¹) = 2
    rw [hx, hinv, one_add_one_eq_two]
  exact eq_one_of_trace_two ρ hρ hdet ((π.comp (algebraMap Ω S)).injective h)

variable {p : ℕ} [Fact p.Prime]

/-- A nonabelian finite p-group contains an element with a distinct,
commuting conjugate. Apply the center theorem to the central quotient. -/
theorem commuting_of_no_commuting_conjugate (H : Type*) [Group H] [Finite H]
    (hp : IsPGroup p H)
    (hall : ∀ x y : H, Commute (y * x * y⁻¹) x → y * x * y⁻¹ = x) :
    ∀ a b : H, a * b = b * a := by
  intro a b
  by_contra hne
  let Z := Subgroup.center H
  let π := QuotientGroup.mk' Z
  have hqb : π b ≠ 1 := by
    intro h
    exact hne (Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff b).mp h) a)
  have hnt : Nontrivial (H ⧸ Z) := ⟨π b, 1, hqb⟩
  have hZ := (hp.to_quotient Z).center_nontrivial
  obtain ⟨u, hu⟩ := exists_ne (1 : Subgroup.center (H ⧸ Z))
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z u.val
  change π x = u.val at hx
  have hxZ : x ∈ Z := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    let c := y * x * y⁻¹
    have hc : c * x⁻¹ ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (y * x * y⁻¹ * x⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx,
        Subgroup.mem_center_iff.mp u.property (π y), mul_inv_cancel_right, mul_inv_cancel]
    have hcomm : Commute c x := by
      have hh := Subgroup.mem_center_iff.mp hc x
      rw [mul_assoc c, inv_mul_cancel, mul_one, ← mul_assoc] at hh
      exact (mul_inv_eq_iff_eq_mul.mp hh).symm
    exact mul_inv_eq_iff_eq_mul.mp (hall x y hcomm)
  apply hu
  apply Subtype.ext
  rw [← hx]
  exact (QuotientGroup.eq_one_iff x).mpr hxZ

/-- If a conjugation inverts a wild element of order greater than two,
a power already exhibits inversion of order p (odd p) or four (p = 2). -/
theorem wild_inversion_reduction (P : Subgroup G) (hp : IsPGroup p P)
    (h4 : ∀ x y : G, (if p = 2 then orderOf x = 4 else orderOf x = p) →
      y * x * y⁻¹ ≠ x⁻¹)
    {x y : G} (hx : x ∈ P) (hinv : y * x * y⁻¹ = x⁻¹) : x⁻¹ = x := by
  by_contra hne
  obtain ⟨k, hk⟩ := hp.exists_orderOf_eq_pow (⟨x, hx⟩ : P)
  rw [← Subgroup.orderOf_coe] at hk
  change orderOf x = p ^ k at hk
  have hnd : ¬ orderOf x ∣ 2 := by
    intro h
    have hsq := orderOf_dvd_iff_pow_eq_one.mp h
    rw [pow_two] at hsq
    exact hne (inv_eq_of_mul_eq_one_right hsq)
  let m := if p = 2 then 4 else p
  have hm : m ∣ orderOf x := by
    rw [hk]
    by_cases h2 : p = 2
    · have hk2 : 2 ≤ k := by
        by_contra! h
        apply hnd
        rw [hk, h2]
        exact Nat.pow_dvd_pow 2 (show k ≤ 1 from by omega)
      rw [show m = 4 from by simp [m, h2], h2]
      exact Nat.pow_dvd_pow 2 hk2
    · have hk1 : 1 ≤ k := by
        by_contra! h
        apply hnd
        rw [hk, show k = 0 from by omega, pow_zero]
        exact one_dvd _
      rw [show m = p from by simp [m, h2]]
      simpa using Nat.pow_dvd_pow p hk1
  let n := orderOf x / m
  have hn : orderOf (x ^ n) = m := orderOf_pow_orderOf_div (orderOf_pos x).ne' hm
  have hs : (if p = 2 then orderOf (x ^ n) = 4 else orderOf (x ^ n) = p) := by
    rw [hn]
    unfold m
    split <;> rfl
  apply h4 (x ^ n) y hs
  change (MulAut.conj y) (x ^ n) = _
  rw [map_pow, MulAut.conj_apply, hinv, inv_pow]

include hρ hdet in
/-- The no-inversion obstruction at orders p and 4 forces cyclicity of
inertia. Only cyclicity of the tame quotient is needed, without its
coprimality to p. -/
theorem inertia_cyclic (P : Subgroup G) [P.Normal] (hp : IsPGroup p P)
    [IsCyclic (G ⧸ P)]
    (h4 : ∀ x y : G, (if p = 2 then orderOf x = 4 else orderOf x = p) →
      y * x * y⁻¹ ≠ x⁻¹) : IsCyclic G := by
  have hconj (x y : G) (hx : x ∈ P) (hc : Commute (y * x * y⁻¹) x) :
      y * x * y⁻¹ = x := by
    have ht : (ρ (y * x * y⁻¹)).trace = (ρ x).trace := by
      rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel,
        map_one, one_mul]
    rcases eq_or_inv_of_commute_of_trace_eq ρ hρ hdet hc ht with h | h
    · exact h
    · exact h.trans (wild_inversion_reduction P hp h4 hx h)
  have hP : ∀ x y : P, x * y = y * x := by
    apply commuting_of_no_commuting_conjugate P hp
    intro x y hc
    apply Subtype.ext
    exact hconj x y x.property (hc.map P.subtype)
  have hcentral : P ≤ Subgroup.center G := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : y * x * y⁻¹ ∈ P := Subgroup.Normal.conj_mem inferInstance x hx y
    have hc : Commute (y * x * y⁻¹) x :=
      congrArg Subtype.val (hP ⟨_, hy⟩ ⟨_, hx⟩)
    exact mul_inv_eq_iff_eq_mul.mp (hconj x y hx hc)
  apply cyclic_of_commuting ρ hρ hdet
  have hk : (QuotientGroup.mk' P).ker ≤ Subgroup.center G := by
    simpa using hcentral
  exact ((QuotientGroup.mk' P).isMulCommutative_of_isCyclic_of_ker_le_center hk).is_comm.comm
end ESWild

#print axioms ESWild.eq_or_inv_of_commute_of_trace_eq
#print axioms ESWild.cyclic_of_commuting
#print axioms ESWild.inertia_cyclic
#check @ESWild.inertia_cyclic
