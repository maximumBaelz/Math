import LieAlgebraE

/-! Scalar extension of a division algebra over a possibly transcendental
field. This includes the fields of coefficients inside an ℓ-adic closure. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Module
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open NumberFieldES.Lie
section
variable {E D L R : Type} [Field E] [Field L] [Algebra E L] [DivisionRing D]
    [Algebra E D] [Algebra.IsCentral E D]
    [Ring R] [Nontrivial R] [Algebra L R] [Algebra E R] [IsScalarTower E L R]
    (ρ : D →ₐ[E] R)

theorem extension_injective : Function.Injective (extend (L := L) ρ) := by
  let I := Module.Free.ChooseBasisIndex E L
  let b : Basis I E L := Module.Free.chooseBasis E L
  have decomp (t : L ⊗[E] D) : ∃ s : Finset I, ∀ s' : Finset I, s ⊆ s' →
      ∃ u : I → D, t = ∑ i ∈ s', b i ⊗ₜ[E] u i := by
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
      refine ⟨(b.repr a).support, ?_⟩
      intro s hs
      refine ⟨fun i => b.repr a i • x, ?_⟩
      have ea : ∑ i ∈ s, b.repr a i • b i = a := by
        refine Eq.trans ?_ (b.linearCombination_repr a)
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        symm
        exact Finset.sum_subset hs fun i _ hi =>
          by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, ea]
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, ?_⟩
      intro r hr
      obtain ⟨u, hu⟩ := hs r ((Finset.subset_union_left).trans hr)
      obtain ⟨v, hv⟩ := ht r ((Finset.subset_union_right).trans hr)
      exact ⟨fun i => u i + v i, by simp only [hu, hv, TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨s, hs⟩ := decomp x
  obtain ⟨u, he⟩ := hs s (le_refl s)
  rw [he, map_sum] at hx
  have h : ∑ i ∈ s, b i • ρ (u i) = 0 := by
    simp only [Algebra.smul_def]
    exact hx
  rw [he]
  apply Finset.sum_eq_zero
  intro i hi
  rw [independent_action ρ b.linearIndependent _ _ h i hi, TensorProduct.tmul_zero]
end

theorem split_over {E D L W : Type} [Field E] [Field L] [Algebra E L]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D]
    [AddCommGroup W] [Nontrivial W] [Module L W] [Module E W] [IsScalarTower E L W]
    [FiniteDimensional L W] (hr : finrank E D = 2 ^ 2)
    (hw : finrank L W ≤ 2) (ρ : D →ₐ[E] Module.End L W) :
    Nonempty ((L ⊗[E] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) := by
  have : FiniteDimensional E D := Module.finite_of_finrank_pos (by rw [hr]; decide)
  let f : L ⊗[E] D →ₐ[L] Module.End L W := extend ρ
  have hi : Function.Injective f.toLinearMap := extension_injective ρ
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  have heq : finrank L (L ⊗[E] D) = finrank L (Module.End L W) := by
    refine Nat.le_antisymm hl ?_
    rw [Module.finrank_baseChange, hr, Module.finrank_linearMap, pow_two]
    exact Nat.mul_le_mul hw hw
  have hwd : finrank L W = 2 := by
    rw [Module.finrank_baseChange, hr, Module.finrank_linearMap, ← pow_two] at heq
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0) heq).symm
  let u := AlgEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq
      (f := f.toLinearMap)).mp hi⟩
  exact ⟨u.trans (LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq L W hwd))⟩
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.split_over
