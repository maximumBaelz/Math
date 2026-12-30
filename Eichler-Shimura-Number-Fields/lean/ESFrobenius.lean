import ESWild02
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Frobenius and cyclic inertia in the local theorem

The arithmetic exclusions of Lemma 4 are explicit inputs.
The tame power law is imposed only in the quotient by wild inertia.
-/

set_option autoImplicit false

namespace ESFrobenius

variable {Γ : Type*} [Group Γ] {p q : ℕ}

/-- The orders singled out in the local obstruction. -/
def obstructionOrder (n : ℕ) : Prop := (n.Prime ∧ Odd n) ∨ n = 4

/-- A prime-to-p cyclic subgroup meets the wild p-group trivially.
This version only needs a power to die in the quotient. -/
theorem order_dvd_of_tame_power_eq_one (hp : p.Prime)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P)
    {x : Γ} (hx : ¬ p ∣ orderOf x) {a : ℕ}
    (ha : (QuotientGroup.mk' P x) ^ a = 1) : orderOf x ∣ a := by
  have hmem : x ^ a ∈ P := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact ha
  obtain ⟨k, hk⟩ := hP ⟨x ^ a, hmem⟩
  apply ((hp.coprime_iff_not_dvd.mpr hx).symm.pow_right k).dvd_of_dvd_mul_right
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul]
  exact congrArg P.subtype hk

/-- If inertia of prime-to-p order is inverted by Frobenius, the tame
power law implies q ≡ -1 modulo its order. -/
theorem order_dvd_add_one_of_inverted (hp : p.Prime)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) (φ : MulAut Γ)
    (htame : ∀ x, QuotientGroup.mk' P (φ x) = (QuotientGroup.mk' P x) ^ q)
    {x : Γ} (hx : ¬ p ∣ orderOf x) (hinv : φ x = x⁻¹) :
    orderOf x ∣ q + 1 := by
  apply order_dvd_of_tame_power_eq_one hp P hP hx
  rw [pow_succ, ← htame, hinv, map_inv, inv_mul_cancel]

/-- If an element is moved and inverted, one of its powers has an
obstruction order and is still inverted. This also treats order 1 and 2. -/
theorem exists_inverted_power [Finite Γ] (φ : MulAut Γ) {x : Γ}
    (hmoved : φ x ≠ x) (hinv : φ x = x⁻¹) :
    ∃ y, obstructionOrder (orderOf y) ∧ φ y = y⁻¹ := by
  have hgt : 2 < orderOf x := by
    by_contra! h
    have hp := orderOf_pos x
    have hd : orderOf x ∣ 2 := by
      rcases (show orderOf x = 1 ∨ orderOf x = 2 by omega) with h1 | h2
      · rw [h1]
        exact one_dvd _
      · rw [h2]
    have hx : x * x = 1 := by
      rw [← pow_two, ← orderOf_dvd_iff_pow_eq_one]
      exact hd
    exact hmoved (hinv.trans (inv_eq_of_mul_eq_one_right hx))
  obtain ⟨n, hd, hn⟩ : ∃ n, n ∣ orderOf x ∧ obstructionOrder n := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hgt with h | ⟨r, hr, hd, ho⟩
    · exact ⟨4, h, Or.inr rfl⟩
    · exact ⟨r, hd, Or.inl ⟨hr, ho⟩⟩
  refine ⟨x ^ (orderOf x / n), ?_, ?_⟩
  · rwa [orderOf_pow_orderOf_div (orderOf_pos x).ne' hd]
  · rw [map_pow, hinv, inv_pow]

/-- The order obstruction and tame power law rule out every nontrivial
action once each element is either fixed or inverted. -/
theorem fixed_of_dichotomy [Finite Γ] (hp : p.Prime)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P)
    (φ : MulAut Γ)
    (htame : ∀ x, QuotientGroup.mk' P (φ x) = (QuotientGroup.mk' P x) ^ q)
    (hexcl : ∀ x, obstructionOrder (orderOf x) →
      p ∣ orderOf x ∨ orderOf x ∣ q + 1 → φ x ≠ x⁻¹)
    (hdich : ∀ x, φ x = x ∨ φ x = x⁻¹) : ∀ x, φ x = x := by
  intro x
  by_contra h
  obtain ⟨y, hy, hinv⟩ := exists_inverted_power φ h ((hdich x).resolve_left h)
  apply hexcl y hy _ hinv
  by_cases hd : p ∣ orderOf y
  · exact Or.inl hd
  · exact Or.inr (order_dvd_add_one_of_inverted hp P hP φ htame hd hinv)

/-- The full prime-to-p part of the inertia order divides q - 1.
No equality between the wild subgroup and a Sylow subgroup is needed. -/
theorem prime_to_p_dvd_sub_one [Finite Γ] [IsCyclic Γ] (hp : p.Prime)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P)
    (φ : MulAut Γ)
    (htame : ∀ x, QuotientGroup.mk' P (φ x) = (QuotientGroup.mk' P x) ^ q)
    (hfixed : ∀ x, φ x = x) :
    ordCompl[p] (Nat.card Γ) ∣ q - 1 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Γ)
  let a := ordCompl[p] (Nat.card Γ)
  have hd : a ∣ orderOf g := hg.symm ▸ Nat.ordCompl_dvd _ _
  let x := g ^ (orderOf g / a)
  have hx : orderOf x = a := orderOf_pow_orderOf_div (orderOf_pos g).ne' hd
  have hnp : ¬ p ∣ orderOf x := by
    rw [hx]
    exact Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
  change a ∣ q - 1
  rw [← hx]
  apply order_dvd_of_tame_power_eq_one hp P hP hnp
  by_cases hq : 1 ≤ q
  · rw [pow_sub _ hq, pow_one, ← htame, hfixed, mul_inv_cancel]
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]

/-- Simultaneous conjugation does not change the trace. -/
theorem trace_of_intertwining {K : Type*} [Field K]
    {A B J : Matrix (Fin 2) (Fin 2) K} (hJ : IsUnit J) (h : J * A = B * J) :
    B.trace = A.trace := by
  obtain ⟨j, rfl⟩ := hJ
  calc
    _ = (B * (j : Matrix (Fin 2) (Fin 2) K) * (↑(j⁻¹) : Matrix (Fin 2) (Fin 2) K)).trace := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = ((j : Matrix (Fin 2) (Fin 2) K) * A * (↑(j⁻¹) : Matrix (Fin 2) (Fin 2) K)).trace := by rw [h]
    _ = _ := by rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

/-- A Hausdorff topological group generated topologically by the
inertia image and a centralizing Frobenius lift is abelian. -/
theorem abelian_of_generators [IsCyclic Γ] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (i : Γ →* G) (j : G) (hc : ∀ x, Commute j (i x))
    (hgen : (Subgroup.closure (insert j (Set.range i))).topologicalClosure = ⊤) :
    IsMulCommutative G := by
  let _ := IsCyclic.commGroup (α := Γ)
  have hpair : (insert j (Set.range i)).Pairwise Commute := by
    rintro x (rfl | ⟨x, rfl⟩) y (rfl | ⟨y, rfl⟩) _
    · exact Commute.refl _
    · exact hc _
    · exact (hc _).symm
    · exact (Commute.all x y).map i
  let _ := Subgroup.isMulCommutative_closure hpair
  have hab := Subgroup.isMulCommutative_topologicalClosure (Subgroup.closure (insert j (Set.range i)))
  rw [hgen] at hab
  exact IsMulCommutative.of_comm fun x y => congrArg (Subgroup.subtype (⊤ : Subgroup G))
    (isMulCommutative_iff.mp hab ⟨x, trivial⟩ ⟨y, trivial⟩)

section MatrixAction

variable [Finite Γ] {K : Type*} [Field K] [CharZero K]

/-- For a faithful two-dimensional determinant-one action of cyclic inertia,
an invertible Frobenius intertwiner fixes inertia pointwise under the
arithmetic obstruction of Lemma 4(2). -/
theorem frobenius_on_cyclic [IsCyclic Γ] (hp : p.Prime)
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) K) (hi : Function.Injective ρ)
    (hdet : ∀ x, (ρ x).det = 1)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P)
    (φ : MulAut Γ) (j : Matrix (Fin 2) (Fin 2) K)
    (hj : IsUnit j) (hφ : ∀ x, j * ρ x = ρ (φ x) * j)
    (htame : ∀ x, QuotientGroup.mk' P (φ x) = (QuotientGroup.mk' P x) ^ q)
    (h4j : ∀ x, obstructionOrder (orderOf x) →
      p ∣ orderOf x ∨ orderOf x ∣ q + 1 → φ x ≠ x⁻¹) :
    (∀ x, φ x = x) ∧ (∀ x, Commute j (ρ x)) ∧ ordCompl[p] (Nat.card Γ) ∣ q - 1 := by
  let _ := IsCyclic.commGroup (α := Γ)
  have hf : ∀ x, φ x = x := by
    apply fixed_of_dichotomy hp P hP φ htame h4j
    intro x
    exact ESWild.eq_or_inv_of_commute_of_trace_eq ρ hi hdet (Commute.all _ _)
      (trace_of_intertwining hj (hφ x))
  exact ⟨hf, fun x => (hφ x).trans (by rw [hf]), prime_to_p_dvd_sub_one hp P hP φ htame hf⟩

/-- The finite inertia and Frobenius conclusions of the local theorem.
The conjugation action is induced by the exact sequence and the matrix
intertwining identity follows from the representation. The two explicit
no-inversion hypotheses are the two parts of Lemma 4. -/
theorem inertia_and_frobenius {G Q : Type*} [Group G] [Group Q]
    (S : GroupExtension Γ G Q) (J : G) (hp : p.Prime)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (hi : Function.Injective (ρ.comp S.inl))
    (hdet : ∀ x, (ρ (S.inl x)).det = 1)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) [IsCyclic (Γ ⧸ P)]
    (htame : ∀ x, QuotientGroup.mk' P (S.conjAct J x) = (QuotientGroup.mk' P x) ^ q)
    (h4 : ∀ x y : Γ, (if p = 2 then orderOf x = 4 else orderOf x = p) →
      y * x * y⁻¹ ≠ x⁻¹)
    (h4j : ∀ x : Γ, obstructionOrder (orderOf x) →
      p ∣ orderOf x ∨ orderOf x ∣ q + 1 → J * S.inl x * J⁻¹ ≠ S.inl (x⁻¹)) :
    IsCyclic Γ ∧ (∀ x, Commute J (S.inl x)) ∧ ordCompl[p] (Nat.card Γ) ∣ q - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic Γ := ESWild.inertia_cyclic (ρ.comp S.inl) hi hdet P hP h4
  have hφ (x : Γ) : ρ J * (ρ.comp S.inl) x = (ρ.comp S.inl) (S.conjAct J x) * ρ J := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, S.inl_conjAct_comm,
      ← map_mul, ← map_mul, inv_mul_cancel_right]
  have hno (x : Γ) (hn : obstructionOrder (orderOf x))
      (h : p ∣ orderOf x ∨ orderOf x ∣ q + 1) : S.conjAct J x ≠ x⁻¹ := by
    intro he
    apply h4j x hn h
    rw [← S.inl_conjAct_comm, he]
  obtain ⟨hf, _, hd⟩ := frobenius_on_cyclic hp (ρ.comp S.inl) hi hdet P hP
    (S.conjAct J) (ρ J) ((Group.isUnit J).map ρ) hφ htame hno
  refine ⟨hcyc, ?_, hd⟩
  intro x
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← S.inl_conjAct_comm, hf]

end MatrixAction

end ESFrobenius

#print axioms ESFrobenius.fixed_of_dichotomy
#print axioms ESFrobenius.prime_to_p_dvd_sub_one
#print axioms ESFrobenius.trace_of_intertwining
#print axioms ESFrobenius.abelian_of_generators
#print axioms ESFrobenius.frobenius_on_cyclic
#print axioms ESFrobenius.inertia_and_frobenius