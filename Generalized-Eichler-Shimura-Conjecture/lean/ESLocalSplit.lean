import Mathlib

/-!
# Splitting a local quotient after Frobenius centralizes inertia

The data are an exact sequence, a continuous section, and a topological
generator of the quotient. The section is not assumed central. Its image
commutes with inertia by density once its Frobenius generator does.
-/

set_option autoImplicit false

namespace ESFrobenius

variable {Γ G Q : Type*} [Group Γ] [Group G] [Group Q]

section Procyclic

variable [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [TopologicalSpace Q]

/-- A continuous homomorphism on a procyclic group centralizes a fixed
element if the image of one dense generator centralizes it. -/
theorem commute_of_dense_powers (s : Q →* G) (hs : Continuous s)
    (z : Q) (hz : Dense (Subgroup.zpowers z : Set Q))
    (a : G) (ha : Commute (s z) a) : ∀ y, Commute a (s y) := by
  have hclosed : IsClosed {y | a * s y = s y * a} :=
    isClosed_eq (continuous_const.mul hs) (hs.mul continuous_const)
  have hsub : (Subgroup.zpowers z : Set Q) ⊆ {y | a * s y = s y * a} := by
    intro y hy
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    change a * s (z ^ n) = s (z ^ n) * a
    rw [map_zpow]
    exact ha.symm.zpow_right _
  exact fun y => closure_minimal hsub hclosed (hz y)

end Procyclic

/-- A Hausdorff group with a dense cyclic subgroup is abelian. -/
theorem abelian_of_dense_powers [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (z : Q) (hz : Dense (Subgroup.zpowers z : Set Q)) : IsMulCommutative Q := by
  have h₁ := commute_of_dense_powers (MonoidHom.id Q) continuous_id z hz z (Commute.refl _)
  exact IsMulCommutative.of_comm fun x y =>
    commute_of_dense_powers (MonoidHom.id Q) continuous_id z hz x (h₁ x) y

section Product

variable [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace Q] [CompactSpace Q]

/-- Multiplication identifies the split local quotient with a direct product.
The inverse is continuous by compactness, without an open mapping hypothesis. -/
theorem split_extension (i : Γ →* G) (π : G →* Q) (s : Q →* G)
    (hi : Function.Injective i) (hexact : i.range = π.ker)
    (hs : Function.LeftInverse π s) (hsc : Continuous s)
    (z : Q) (hz : Dense (Subgroup.zpowers z : Set Q))
    (hj : ∀ x, Commute (s z) (i x)) :
    ∃ e : G ≃ₜ* Γ × Q, ∀ x y, e (i x * s y) = (x, y) := by
  have hc : ∀ x y, Commute (i x) (s y) :=
    fun x => commute_of_dense_powers s hsc z hz (i x) (hj x)
  let f : Γ × Q →* G := i.noncommCoprod s hc
  have hπi (x : Γ) : π (i x) = 1 := by
    rw [← MonoidHom.mem_ker, ← hexact]
    exact ⟨x, rfl⟩
  have hπf (x : Γ) (y : Q) : π (f (x,y)) = y := by
    change π (i x * s y) = y
    rw [map_mul, hπi, one_mul, hs y]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      have hy : y = y' := (hπf x y).symm.trans ((congrArg π he).trans (hπf x' y'))
      subst y'
      exact Prod.ext (hi (mul_right_cancel (show i x * s y = i x' * s y from he))) rfl
    · intro g
      have hm : g * (s (π g))⁻¹ ∈ i.range := by
        rw [hexact, MonoidHom.mem_ker, map_mul, map_inv, hs (π g), mul_inv_cancel]
      obtain ⟨x, hx⟩ := hm
      refine ⟨(x, π g), ?_⟩
      change i x * s (π g) = g
      rw [hx, inv_mul_cancel_right]
  let e := MulEquiv.ofBijective f hf
  have hec : Continuous e.toEquiv :=
    ((continuous_of_discreteTopology : Continuous i).comp continuous_fst).mul
      (hsc.comp continuous_snd)
  let et : Γ × Q ≃ₜ* G :=
    ⟨e, hec, hec.continuous_symm_of_equiv_compact_to_t2⟩
  exact ⟨et.symm, fun x y => et.symm_apply_apply (x,y)⟩

end Product

section Retraction

variable [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace Q]

/-- The first projection retracts onto inertia. Its kernel is exactly the
chosen section, so the quotient by this kernel retains the full inertia. -/
theorem retraction_of_product (i : Γ →* G) (s : Q →* G)
    (e : G ≃ₜ* Γ × Q) (he : ∀ x y, e (i x * s y) = (x, y)) :
    ∃ r : G →* Γ, Continuous r ∧ Function.LeftInverse r i ∧ r.ker = s.range := by
  let r := (MonoidHom.fst Γ Q).comp e.toMulEquiv.toMonoidHom
  have hi (x : Γ) : e (i x) = (x, 1) := by simpa using he x 1
  have hs (y : Q) : e (s y) = (1, y) := by simpa using he 1 y
  refine ⟨r, continuous_fst.comp e.continuous, ?_, ?_⟩
  · intro x
    exact congrArg Prod.fst (hi x)
  · ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    change (e g).1 = 1 ↔ _
    constructor
    · intro hg
      refine ⟨(e g).2, e.injective ?_⟩
      rw [hs, ← hg]
    · rintro ⟨y, rfl⟩
      rw [hs]

/-- The kernel giving the totally ramified quotient is open and of the
claimed index. Its quotient is cyclic and identified with inertia. -/
theorem cyclic_quotient [DiscreteTopology Γ] [IsCyclic Γ] (i : Γ →* G) (r : G →* Γ)
    (hr : Continuous r) (hi : Function.LeftInverse r i) :
    IsOpen (r.ker : Set G) ∧ r.ker.index = Nat.card Γ ∧
      IsCyclic (G ⧸ r.ker) ∧ Nonempty ((G ⧸ r.ker) ≃* Γ) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective r (fun x => ⟨i x, hi x⟩)
  refine ⟨?_, ?_, e.isCyclic.mpr inferInstance, ⟨e⟩⟩
  · exact (isOpen_discrete ({1} : Set Γ)).preimage hr
  · rw [Subgroup.index_eq_card]
    exact Nat.card_congr e.toEquiv

end Retraction

section LocalQuotient

variable [Finite Γ] [IsCyclic Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q]

/-- If the lift of a topological generator centralizes cyclic inertia,
the entire group is abelian. The quotient by the image of the section
is cyclic, of the same order as inertia. -/
theorem local_quotient (i : Γ →* G) (π : G →* Q) (s : Q →* G)
    (hi : Function.Injective i) (hexact : i.range = π.ker)
    (hs : Function.LeftInverse π s) (hsc : Continuous s)
    (z : Q) (hz : Dense (Subgroup.zpowers z : Set Q))
    (hj : ∀ x, Commute (s z) (i x)) :
    IsMulCommutative G ∧ Nonempty (G ≃ₜ* Γ × Q) ∧
      ∃ r : G →* Γ, Continuous r ∧ Function.LeftInverse r i ∧ r.ker = s.range ∧
        IsOpen (r.ker : Set G) ∧ r.ker.index = Nat.card Γ ∧
        IsCyclic (G ⧸ r.ker) ∧ Nonempty ((G ⧸ r.ker) ≃* Γ) := by
  obtain ⟨e, he⟩ := split_extension i π s hi hexact hs hsc z hz hj
  obtain ⟨r, hr, hri, hker⟩ := retraction_of_product i s e he
  let _ : IsMulCommutative Q := abelian_of_dense_powers z hz
  exact ⟨e.symm.surjective.isMulCommutative inferInstance, ⟨e⟩, r, hr, hri, hker,
    cyclic_quotient i r hr hri⟩

end LocalQuotient

end ESFrobenius

#print axioms ESFrobenius.abelian_of_dense_powers
#print axioms ESFrobenius.split_extension
#print axioms ESFrobenius.retraction_of_product
#print axioms ESFrobenius.cyclic_quotient
#print axioms ESFrobenius.local_quotient