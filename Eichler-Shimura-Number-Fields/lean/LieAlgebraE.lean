import Mathlib
/-! Scalar extension of an action of a central division algebra. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Module
open scoped TensorProduct Classical
namespace NumberFieldES.Lie

section
variable {E D L R : Type} [Field E] [Field L] [Algebra E L] [DivisionRing D]
    [Algebra E D] [Algebra.IsCentral E D]
    [Ring R] [Nontrivial R] [Algebra L R] [Algebra E R] [IsScalarTower E L R]
    (ρ : D →ₐ[E] R)

/-- In a linear relation over the larger field, normalize at one nonzero
coefficient and commute with every element of the division algebra.
The shorter relations force all normalized coefficients into the centre. -/
theorem independent_action {ι : Type} {b : ι → L} (hb : LinearIndependent E b)
    (s : Finset ι) (u : ι → D) (h : ∑ i ∈ s, b i • ρ (u i) = 0) :
    ∀ i ∈ s, u i = 0 := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at h
    by_cases hz : u j = 0
    · simp [hz] at h
      exact fun i hi => (Finset.mem_insert.mp hi).elim
        (fun e => e.symm ▸ hz) (ih u h i)
    let v (i) := u i * (u j)⁻¹
    have hv : b j • (1 : R) + ∑ i ∈ s, b i • ρ (v i) = 0 := by
      have hh := congrArg (· * ρ (u j)⁻¹) h
      simp only [add_mul, Finset.sum_mul, smul_mul_assoc, ← map_mul, mul_inv_cancel₀ hz,
        map_one, zero_mul] at hh
      exact hh
    have hcen (i) (hi : i ∈ s) : v i ∈ Subalgebra.center E D := by
      apply Subalgebra.mem_center_iff.mpr
      intro x
      have hs : ∑ k ∈ s, b k • ρ (x * v k - v k * x) = 0 := by
        have he : ∑ k ∈ s, b k • ρ (v k) = -(b j • (1 : R)) :=
          eq_neg_of_add_eq_zero_right hv
        have hm := congrArg (fun z => ρ x * z - z * ρ x) he
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
          mul_neg, neg_mul, mul_one, one_mul, sub_self] at hm
        simpa only [map_sub, map_mul, smul_sub, Finset.sum_sub_distrib] using hm
      exact sub_eq_zero.mp (ih _ hs i hi)
    have he (i) (hi : i ∈ insert j s) : ∃ a, algebraMap E D a = v i := by
      rcases Finset.mem_insert.mp hi with rfl | h'
      · exact ⟨1, by simp [v, hz]⟩
      · exact Algebra.mem_bot.mp (Algebra.IsCentral.out (hcen i h'))
    choose! c hc using he
    have hj' := hc j (Finset.mem_insert_self j s)
    have hcj : c j = 1 := (algebraMap E D).injective (by simpa [v, hz] using hj')
    have hh : ∑ i ∈ insert j s, c i • b i = 0 := by
      apply (algebraMap L R).injective
      rw [map_sum, map_zero]
      have hr : ∑ i ∈ insert j s, b i • ρ (v i) = 0 := by
        rw [Finset.sum_insert hj, show v j = 1 by simp [v, hz], map_one]
        exact hv
      refine (Finset.sum_congr rfl ?_).trans hr
      intro i hi
      rw [← hc i hi, ρ.commutes, IsScalarTower.algebraMap_apply E L R, Algebra.smul_def,
        Algebra.smul_def, map_mul, Algebra.commutes]
    have h0 := linearIndependent_iff'.mp hb _ _ hh j (Finset.mem_insert_self j s)
    exact False.elim (one_ne_zero (hcj.symm.trans h0))

def extend : L ⊗[E] D →ₐ[L] R :=
  Algebra.TensorProduct.lift (Algebra.ofId L R) ρ (fun a x => Algebra.commutes a (ρ x))

theorem extend_inj [FiniteDimensional E L] : Function.Injective (extend (L := L) ρ) := by
  let b := Module.finBasis E L
  have decomp (t : L ⊗[E] D) : ∃ u : Fin (finrank E L) → D, t = ∑ i, (b i) ⊗ₜ[E] (u i) := by
    induction t using TensorProduct.inductionOn with

    | tmul a x =>
      refine ⟨fun i => b.repr a i • x, ?_⟩
      simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.sum_repr]
    | add a b ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact ⟨fun i => u i + w i, by simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨u, rfl⟩ := decomp x
  rw [map_sum] at hx
  have h : ∑ i, b i • ρ (u i) = 0 := by
    simp only [Algebra.smul_def]
    exact hx
  apply Finset.sum_eq_zero
  intro i hi
  rw [independent_action ρ b.linearIndependent _ _ h i hi, TensorProduct.tmul_zero]
end

/-- A nonzero descended action of a central division algebra already
forces equality in the upper bound on the dimension of the module. -/
theorem split {E D L W : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [AddCommGroup W] [Nontrivial W] [Module L W] [Module E W] [IsScalarTower E L W]
    [FiniteDimensional L W] {d : ℕ} (hd : 0 < d) (hr : finrank E D = d ^ 2)
    (hw : finrank L W ≤ d) (ρ : D →ₐ[E] Module.End L W) :
    finrank L W = d ∧ Nonempty ((L ⊗[E] D) ≃ₐ[L] Module.End L W) := by
  have : FiniteDimensional E D := Module.finite_of_finrank_pos (hr ▸ pow_pos hd 2)
  let f : L ⊗[E] D →ₐ[L] Module.End L W := extend ρ
  have hi : Function.Injective f.toLinearMap := extend_inj ρ
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  have heq : finrank L (L ⊗[E] D) = finrank L (Module.End L W) := by
    refine Nat.le_antisymm hl ?_
    rw [Module.finrank_baseChange, hr, Module.finrank_linearMap, pow_two]
    exact Nat.mul_le_mul hw hw
  have hwd : finrank L W = d := by
    rw [Module.finrank_baseChange, hr, Module.finrank_linearMap, ← pow_two] at heq
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0) heq).symm
  exact ⟨hwd, ⟨AlgEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
      (f := f.toLinearMap)).mp hi⟩⟩⟩

section descent
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (L : Subfield ℂ) (p : ℂ →ₗ[L] L) (hp : p 1 = 1)
    (T : V →ₗ[L] V)
    (h : ∀ (c : ℂ) (v : V), T (c • T v) = (p c : L) • T v)

include hp h in
/-- Coefficients of an L-independent family in the descended subspace
remain independent over C. Apply the retraction after scaling by the
inverse of a putative nonzero coefficient. -/
theorem lifted_independent {ι : Type} {w : ι → LinearMap.range T}
    (hw : LinearIndependent L w) :
    LinearIndependent ℂ (fun i => (w i : V)) := by
  apply linearIndependent_iff'.mpr
  intro s f hf j hj
  by_contra hn
  have eq : ∑ i ∈ s, p ((f j)⁻¹ * f i) • w i = (0 : LinearMap.range T) := by
    apply (LinearMap.range T).subtype_injective
    rw [map_sum, map_zero]
    have he := congrArg (fun v => T ((f j)⁻¹ • v)) hf
    simp only [Finset.smul_sum, smul_smul, map_sum, smul_zero, map_zero] at he
    refine (Finset.sum_congr rfl ?_).trans he
    intro i _
    rw [map_smul]
    change p ((f j)⁻¹ * f i) • (w i : V) = T (_ • (w i : V))
    obtain ⟨v, hv⟩ := (w i).property
    rw [← hv, h]
  have h0 := linearIndependent_iff'.mp hw _ _ eq j hj
  rw [inv_mul_cancel₀ hn, hp] at h0
  exact one_ne_zero h0

include hp h in
theorem small_image :
    FiniteDimensional L (LinearMap.range T) ∧
    finrank L (LinearMap.range T) ≤ finrank ℂ V := by
  let b := Module.Free.chooseBasis L (LinearMap.range T)
  have hh := lifted_independent L p hp T h b.linearIndependent
  have := hh.finite
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex L (LinearMap.range T))
  have := Module.Finite.of_basis b
  exact ⟨inferInstance, by rw [Module.finrank_eq_card_basis b]; exact hh.fintype_card_le_finrank⟩

end descent
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.extend_inj
#print axioms NumberFieldES.Lie.split
#print axioms NumberFieldES.Lie.small_image
