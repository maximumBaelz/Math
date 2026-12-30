import ESCyclicField
import ESProfiniteFrob

/-!
# Realizing the local quotient inside the algebraic closure

The arithmetic identification of inertia with the kernel of the residue
action is explicit. We prove surjectivity onto the field Galois group,
and triviality of the inertia action after restricting to the extension.
-/

set_option autoImplicit false
noncomputable section

namespace ESFrobenius

open NumberFieldES.GoodReduction Module

universe u

variable {F Γ : Type*} [Field F] [CharZero F] [Group Γ]
    {G : Type u} [Group G] [TopologicalSpace G]

/-- The Galois criterion for total ramification at the specified inertia
subgroup. Every automorphism of the extension lifts to an inertia element. -/
def inertia_surjects (I : Subgroup (AbsGal F)) (L : Extension F) : Prop :=
  ∀ σ : Gal(L/F), ∃ τ ∈ I, ∀ x : L, (σ x : AlgebraicClosure F) = τ x

/-- An extension on which inertia surjects intersects the inertia-fixed
field only in the ground field. -/
theorem inertia_surjects.intersection {I : Subgroup (AbsGal F)}
    {L : Extension F} (h : inertia_surjects I L) (hgal : IsGalois F L) :
    L ⊓ IntermediateField.fixedField I = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply (InfiniteGalois.mem_bot_iff_fixed x).mpr
  intro ω
  obtain ⟨τ, hτ, he⟩ := h (AlgEquiv.restrictNormalHom L ω)
  let y : L := ⟨x, hx.1⟩
  exact (AlgEquiv.restrictNormalHom_apply L ω y).symm.trans
    ((he y).trans ((IntermediateField.mem_fixedField_iff I x).mp hx.2 τ hτ))

/-- A finite cyclic quotient with inertia mapping onto the entire quotient
has a fixed field on which inertia realizes every Galois automorphism. -/
theorem full_inertia_of_full_quotient (I : Subgroup (AbsGal F))
    (R : AbsGal F →* Γ) (hfull : ∀ x, ∃ g ∈ I, R g = x)
    (L : Extension F) (hgal : IsGalois F L) (hfix : L.fixingSubgroup = R.ker) :
    inertia_surjects I L := by
  intro σ
  let t : AbsGal F →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hs : Function.Surjective t := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
  obtain ⟨ω, rfl⟩ := hs σ
  obtain ⟨τ, hτ, hR⟩ := hfull (R ω)
  have he : t ω = t τ := by
    apply inv_mul_eq_one.mp
    rw [← map_inv, ← map_mul, ← MonoidHom.mem_ker]
    have hk : t.ker = R.ker := L.restrictNormalHom_ker.trans hfix
    rw [hk, MonoidHom.mem_ker, map_mul, map_inv, hR, inv_mul_cancel]
  refine ⟨τ, hτ, ?_⟩
  intro x
  rw [he]
  exact AlgEquiv.restrictNormalHom_apply L τ x

/-- Pull back the continuous projection along the given local Galois
quotient. The resulting cyclic extension has full inertia, and the
intersection of its fixing subgroup with inertia is precisely the
original kernel on inertia. -/
theorem cyclic_extension_of_retraction [TopologicalSpace Γ] [DiscreteTopology Γ]
    [IsCyclic Γ] (I : Subgroup (AbsGal F))
    (f : AbsGal F →* G) (hf : Continuous f)
    (i : Γ →* G) (hI : I.map f = i.range)
    (r : G →* Γ) (hr : Continuous r) (hri : Function.LeftInverse r i) :
    ∃ L : Extension F, CyclicField L ∧ Nonempty (Gal(L/F) ≃* Γ) ∧
      finrank F L = Nat.card Γ ∧ inertia_surjects I L ∧
      I ⊓ L.fixingSubgroup = I ⊓ f.ker ∧ L.fixingSubgroup = (r.comp f).ker := by
  let R := r.comp f
  have hfull : ∀ x, ∃ g ∈ I, R g = x := by
    intro x
    have hm : i x ∈ I.map f := by
      rw [hI]
      exact ⟨x, rfl⟩
    obtain ⟨g, hg, hx⟩ := hm
    exact ⟨g, hg, (congrArg r hx).trans (hri x)⟩
  have hs : Function.Surjective R := by
    intro x
    obtain ⟨g, _, hg⟩ := hfull x
    exact ⟨g, hg⟩
  have hopen : IsOpen (R.ker : Set (AbsGal F)) :=
    (isOpen_discrete ({1} : Set Γ)).preimage (hr.comp hf)
  obtain ⟨L, hcyc, hfix, he, hd⟩ := cyclic_field_of_quotient R hopen hs
  refine ⟨L, hcyc, he, hd, full_inertia_of_full_quotient I R hfull L hcyc.2.1 hfix, ?_, hfix⟩
  rw [hfix]
  ext g
  rw [Subgroup.mem_inf, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · rintro ⟨hg, hR⟩
    have hm : f g ∈ i.range := by
      rw [← hI]
      exact ⟨g, hg, rfl⟩
    obtain ⟨x, hx⟩ := hm
    change r (f g) = 1 at hR
    rw [← hx, hri x] at hR
    exact ⟨hg, hx.symm.trans (by rw [hR, map_one])⟩
  · rintro ⟨hg, hf'⟩
    exact ⟨hg, (congrArg r hf').trans (map_one r)⟩

variable [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {K : Type*} [Field K] [CharZero K] {p q : ℕ}

/-- Local group and field conclusions of Theorem 3. The map f realizes
the quotient by the inertia kernel. The image of the given inertia is
identified with the kernel of the residue action by exactness. The final
assertion is the unramifiedness condition used by the good reduction
criterion. No reduction theorem for abelian varieties is assumed here. -/
theorem local_field_theorem
    (S : GroupExtension Γ G profiniteZ.{u}) (hπ : Continuous S.rightHom)
    (f : AbsGal F →* G) (hf : Continuous f) (hs : Function.Surjective f)
    (I : Subgroup (AbsGal F)) (hI : I = (S.rightHom.comp f).ker)
    (J : G) (hJ : S.rightHom J = arithmetic) (hp : p.Prime)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (hi : Function.Injective (ρ.comp S.inl))
    (hdet : ∀ x, (ρ (S.inl x)).det = 1)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) [IsCyclic (Γ ⧸ P)]
    (htame : ∀ x, QuotientGroup.mk' P (S.conjAct J x) = (QuotientGroup.mk' P x) ^ q)
    (h4 : ∀ x y : Γ, (if p = 2 then orderOf x = 4 else orderOf x = p) →
      y * x * y⁻¹ ≠ x⁻¹)
    (h4j : ∀ x : Γ, obstructionOrder (orderOf x) →
      p ∣ orderOf x ∨ orderOf x ∣ q + 1 → J * S.inl x * J⁻¹ ≠ S.inl (x⁻¹)) :
    IsCyclic Γ ∧ ordCompl[p] (Nat.card Γ) ∣ q - 1 ∧ IsMulCommutative G ∧
      (∀ g h : AbsGal F, Commute (ρ (f g)) (ρ (f h))) ∧
      Nonempty (G ≃ₜ* Γ × profiniteZ.{u}) ∧
      ∃ L : Extension F, CyclicField L ∧ Nonempty (Gal(L/F) ≃* Γ) ∧
        finrank F L = Nat.card Γ ∧ inertia_surjects I L ∧
        L ⊓ IntermediateField.fixedField I = ⊥ ∧
        I ⊓ L.fixingSubgroup = f.ker ∧ I ⊓ (ρ.comp f).ker = f.ker ∧
        L.fixingSubgroup = (Subgroup.zpowers J).topologicalClosure.comap f ∧
        ∀ g ∈ I, g ∈ L.fixingSubgroup → ρ (f g) = 1 := by
  obtain ⟨hcyc, hd, hab, he, r, hr, hri, hker, _⟩ :=
    local_group_theorem S hπ J hJ hp ρ hi hdet P hP htame h4 h4j
  have him : I.map f = S.inl.range := by
    rw [hI, S.range_inl_eq_ker_rightHom]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, hy, rfl⟩
  obtain ⟨L, hL, hGal, hdeg, hsurj, hinter, hfix⟩ :=
    cyclic_extension_of_retraction I f hf S.inl him r hr hri
  have hle : f.ker ≤ I := by
    intro g hg
    rw [hI, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  rw [inf_eq_right.mpr hle] at hinter
  have hcomm (g h : AbsGal F) : Commute (ρ (f g)) (ρ (f h)) :=
    (show Commute (f g) (f h) from isMulCommutative_iff.mp hab _ _).map ρ
  refine ⟨hcyc, hd, hab, hcomm, he, L, hL, hGal, hdeg, hsurj,
    hsurj.intersection hL.2.1, hinter, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro g ⟨hg, hρ⟩
      have hm : f g ∈ S.inl.range := by
        rw [← him]
        exact ⟨g, hg, rfl⟩
      obtain ⟨x, hx⟩ := hm
      have hx1 : x = 1 := by
        apply hi
        rw [map_one, MonoidHom.comp_apply, hx]
        exact hρ
      rw [MonoidHom.mem_ker, ← hx, hx1, map_one]
    · refine le_inf hle ?_
      intro g hg
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  · rw [hfix, ← hker]
    rfl
  · intro g hg hfixg
    have hmem : g ∈ f.ker := hinter ▸ (show g ∈ I ⊓ L.fixingSubgroup from ⟨hg, hfixg⟩)
    rw [MonoidHom.mem_ker.mp hmem, map_one]

end ESFrobenius

#print axioms ESFrobenius.inertia_surjects.intersection
#print axioms ESFrobenius.full_inertia_of_full_quotient
#print axioms ESFrobenius.cyclic_extension_of_retraction
#print axioms ESFrobenius.local_field_theorem