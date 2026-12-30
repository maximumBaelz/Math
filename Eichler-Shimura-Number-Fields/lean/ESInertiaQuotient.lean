import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Separation.Connected
import Mathlib.Algebra.Group.Units.Hom

/-!
# The quotient by the inertia kernel of a representation

For a residue homomorphism π and a representation ρ, the inertia kernel
is the intersection of their kernels. The quotient carries the descended
representation and a canonical short exact sequence. We support both the
actual image in the group of units and a chosen faithful model Γ for it.
-/

set_option autoImplicit false
noncomputable section

namespace ESFrobenius

variable {A Q M Γ : Type*} [Group A] [Group Q] [Monoid M] [Group Γ]

/-- The kernel of the action restricted to inertia, viewed inside A. -/
abbrev inertiaKernel (π : A →* Q) (ρ : A →* M) : Subgroup A := π.ker ⊓ ρ.ker

/-- The quotient by the kernel on inertia. -/
abbrev inertiaQuotient (π : A →* Q) (ρ : A →* M) := A ⧸ inertiaKernel π ρ

/-- Projection onto the quotient by the inertia kernel. -/
abbrev project (π : A →* Q) (ρ : A →* M) : A →* inertiaQuotient π ρ :=
  QuotientGroup.mk' (inertiaKernel π ρ)

/-- Residue map on the quotient. -/
def residue (π : A →* Q) (ρ : A →* M) : inertiaQuotient π ρ →* Q :=
  QuotientGroup.lift _ π inf_le_left

/-- The representation factors through the same quotient. -/
def descended (π : A →* Q) (ρ : A →* M) : inertiaQuotient π ρ →* M :=
  QuotientGroup.lift _ ρ inf_le_right

@[simp] theorem residue_project (π : A →* Q) (ρ : A →* M) (a : A) :
    residue π ρ (project π ρ a) = π a := rfl

@[simp] theorem descended_project (π : A →* Q) (ρ : A →* M) (a : A) :
    descended π ρ (project π ρ a) = ρ a := rfl

/-- Construct the exact sequence with any given faithful model of inertia.
The last identity transports conjugation, including the tame power law. -/
theorem exact_of_inertia_model (π : A →* Q) (hπ : Function.Surjective π)
    (ρ : A →* M) (w : π.ker →* Γ) (hw : Function.Surjective w)
    (τ : Γ →* M) (ht : Function.Injective τ)
    (hρ : ∀ x : π.ker, ρ x = τ (w x)) :
    ∃ S : GroupExtension Γ (inertiaQuotient π ρ) Q,
      S.rightHom = residue π ρ ∧
      (∀ x : π.ker, S.inl (w x) = project π ρ x) ∧
      (∀ x, descended π ρ (S.inl x) = τ x) ∧
      ∀ (a : A) (x : π.ker),
        S.conjAct (project π ρ a) (w x) = w (MulAut.conjNormal a x) := by
  let f := (project π ρ).comp π.ker.subtype
  have hle : w.ker ≤ f.ker := by
    intro x hx
    apply (QuotientGroup.eq_one_iff (N := inertiaKernel π ρ) (x : A)).mpr
    refine ⟨x.property, ?_⟩
    change ρ (x : A) = 1
    rw [hρ, MonoidHom.mem_ker.mp hx, map_one]
  let i : Γ →* inertiaQuotient π ρ := w.liftOfSurjective hw ⟨f, hle⟩
  have hi (x : π.ker) : i (w x) = project π ρ x :=
    w.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hw) ⟨f, hle⟩ x
  have hτ (x : Γ) : descended π ρ (i x) = τ x := by
    obtain ⟨x, rfl⟩ := hw x
    rw [hi, descended_project, hρ]
  have hinj : Function.Injective i := by
    intro x y h
    apply ht
    rw [← hτ, ← hτ, h]
  have hr : i.range = (residue π ρ).ker := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := hw x
      rw [hi, MonoidHom.mem_ker, residue_project]
      exact x.property
    · intro hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (inertiaKernel π ρ) y
      exact ⟨w ⟨x, hy⟩, hi ⟨x, hy⟩⟩
  have hs : Function.Surjective (residue π ρ) := by
    intro y
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨project π ρ x, rfl⟩
  let S : GroupExtension Γ (inertiaQuotient π ρ) Q := ⟨i, residue π ρ, hinj, hr, hs⟩
  refine ⟨S, rfl, hi, hτ, ?_⟩
  intro a x
  apply S.inl_injective
  rw [S.inl_conjAct_comm]
  change project π ρ a * i (w x) * (project π ρ a)⁻¹ = i (w (MulAut.conjNormal a x))
  rw [hi, hi, MulAut.conjNormal_apply, map_mul, map_mul, map_inv]

/-- The actual image of inertia as a subgroup of units. -/
abbrev inertiaImage (π : A →* Q) (ρ : A →* M) : Subgroup Mˣ :=
  (ρ.comp π.ker.subtype).toHomUnits.range

/-- Tautological realization of inertia inside the units. -/
abbrev inertiaMap (π : A →* Q) (ρ : A →* M) : π.ker →* inertiaImage π ρ :=
  (ρ.comp π.ker.subtype).toHomUnits.rangeRestrict

/-- The exact sequence with kernel equal to the actual inertia image. -/
theorem exact_of_representation (π : A →* Q) (hπ : Function.Surjective π)
    (ρ : A →* M) :
    ∃ S : GroupExtension (inertiaImage π ρ) (inertiaQuotient π ρ) Q,
      S.rightHom = residue π ρ ∧
      (∀ x : π.ker, S.inl (inertiaMap π ρ x) = project π ρ x) ∧
      (∀ x, descended π ρ (S.inl x) = (x.val : M)) ∧
      ∀ (a : A) (x : π.ker),
        S.conjAct (project π ρ a) (inertiaMap π ρ x) =
          inertiaMap π ρ (MulAut.conjNormal a x) := by
  exact exact_of_inertia_model π hπ ρ (inertiaMap π ρ)
    (MonoidHom.rangeRestrict_surjective _) ((Units.coeHom M).comp (inertiaImage π ρ).subtype)
    (fun _ _ h => Subtype.ext (Units.ext h)) (fun _ => rfl)

section Topology

variable [TopologicalSpace A] [TopologicalSpace Q]

/-- The residue homomorphism remains continuous on the quotient. -/
theorem continuous_residue (π : A →* Q) (hπ : Continuous π) (ρ : A →* M) :
    Continuous (residue π ρ) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hπ

omit [TopologicalSpace Q] in
/-- Continuity descends along the quotient map. -/
theorem continuous_descended [TopologicalSpace M] (π : A →* Q)
    (ρ : A →* M) (hρ : Continuous ρ) : Continuous (descended π ρ) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hρ

/-- A finite kernel over a totally disconnected base cannot contain a
nontrivial connected component in a Hausdorff group. -/
theorem disconnected_of_finite_kernel [IsTopologicalGroup A] [T1Space A]
    [TotallyDisconnectedSpace Q] (π : A →* Q) (hπ : Continuous π)
    (hf : (π.ker : Set A).Finite) : TotallyDisconnectedSpace A := by
  apply totallyDisconnectedSpace_iff_connectedComponent_one.mpr
  have hsub : connectedComponent (1 : A) ⊆ (π.ker : Set A) := by
    intro x hx
    have h := hπ.mapsTo_connectedComponent 1 hx
    rw [map_one, connectedComponent_eq_singleton] at h
    exact h
  have hfin := hf.subset hsub
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_connectedComponent)
  intro x hx
  change x = 1
  by_contra hn
  exact isConnected_connectedComponent.isPreconnected.infinite_of_nontrivial
    ⟨x, hx, 1, mem_connectedComponent, hn⟩ hfin

/-- The quotient by the inertia kernel is totally disconnected. In the
compact case it is therefore a profinite group. -/
theorem inertiaQuotient_disconnected [IsTopologicalGroup A] [TotallyDisconnectedSpace Q]
    [Finite Γ] (π : A →* Q) (hπ : Continuous π) (ρ : A →* M)
    (hclosed : IsClosed (inertiaKernel π ρ : Set A))
    (S : GroupExtension Γ (inertiaQuotient π ρ) Q) (hS : S.rightHom = residue π ρ) :
    TotallyDisconnectedSpace (inertiaQuotient π ρ) := by
  apply disconnected_of_finite_kernel S.rightHom (hS.symm ▸ continuous_residue π hπ ρ)
  rw [← S.range_inl_eq_ker_rightHom]
  exact Set.finite_range S.inl

/-- Continuity of the original representation gives closedness of the
inertia kernel. -/
theorem inertiaKernel_closed [T1Space Q] [TopologicalSpace M] [T1Space M]
    (π : A →* Q) (hπ : Continuous π) (ρ : A →* M) (hρ : Continuous ρ) :
    IsClosed (inertiaKernel π ρ : Set A) :=
  ((isClosed_singleton (x := (1 : Q))).preimage hπ).inter
    ((isClosed_singleton (x := (1 : M))).preimage hρ)

end Topology
end ESFrobenius

#print axioms ESFrobenius.exact_of_inertia_model
#print axioms ESFrobenius.exact_of_representation
#print axioms ESFrobenius.inertiaQuotient_disconnected
#print axioms ESFrobenius.inertiaKernel_closed