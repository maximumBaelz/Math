import Mathlib

/-!
# Extending an open-kernel finite-order character with a prescribed exponent

First quotient by the product of the principal subgroup and the powers.
Baer's criterion extends the resulting complex character of the image
of the open subgroup. Its exponent is then controlled by the quotient.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace NumberFieldES.Wang

@[instance_reducible] private def divisible_units : DivisibleBy (Additive ℂˣ) ℤ := by
  let _ : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj (Additive ℂˣ) ℕ (by
    intro n hn x
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul.val) (Nat.pos_of_ne_zero hn)
    have hne : z ≠ 0 := by
      intro h
      rw [h,zero_pow hn] at hz
      exact x.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hne), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact (Units.val_pow_eq_pow_val _ n).trans hz)
  exact AddGroup.divisibleByIntOfDivisibleByNat _

theorem extend_units {G : Type} [CommGroup G] (H : Subgroup G) (θ : H →* ℂˣ) :
    ∃ χ : G →* ℂˣ, ∀ g : H, χ g.val = θ g := by
  let _ := divisible_units
  have h := (Module.Baer.of_divisible (Additive ℂˣ)).injective
  let f := (MonoidHom.toAdditive H.subtype).toIntLinearMap
  let t := (MonoidHom.toAdditive θ).toIntLinearMap
  have hf : Function.Injective f := fun _ _ he => Subtype.ext he
  obtain ⟨c, hc⟩ := h.out f hf t
  exact ⟨MonoidHom.toAdditive.symm c.toAddMonoidHom, fun g => hc (.ofMul g)⟩

theorem descend {D G : Type} [CommGroup D] [CommGroup G] (f : D →* G) (θ : D →* ℂˣ)
    (h : f.ker ≤ θ.ker) : ∃ χ : G →* ℂˣ, ∀ g, χ (f g) = θ g := by
  let e := QuotientGroup.quotientKerEquivRange f
  let t := QuotientGroup.lift f.ker θ h
  obtain ⟨c, hc⟩ := extend_units f.range (t.comp e.symm.toMonoidHom)
  refine ⟨c, fun g => ?_⟩
  have he := hc (e (QuotientGroup.mk g))
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at he
  exact he

variable {I : Type} [CommGroup I] [TopologicalSpace I] [IsTopologicalGroup I]
    {K : Type} [CommGroup K]

theorem extend_exponent (P : K →* I) (U : OpenSubgroup I) (θ : I →* ℂˣ)
    (ht : IsOpen (θ.ker : Set I)) (N : ℕ)
    (hpow : ∀ a x, P a * x ^ N ∈ U → θ (P a * x ^ N) = 1) :
    ∃ μ : I →* ℂˣ, IsOpen (μ.ker : Set I) ∧ (∀ u, μ (P u) = 1) ∧
      (∀ x, μ x ^ N = 1) ∧ ∀ x ∈ U, μ x = θ x := by
  let D : Subgroup I := P.range ⊔ (powMonoidHom N).range
  let f := QuotientGroup.mk' D
  have hk : (f.comp U.toSubgroup.subtype).ker ≤ (θ.comp U.toSubgroup.subtype).ker := by
    intro z hz
    have hd : z.val ∈ D := (QuotientGroup.eq_one_iff z.val).mp hz
    obtain ⟨_,⟨a, rfl⟩,_,⟨x, rfl⟩,he⟩ := Subgroup.mem_sup.mp hd
    change P a * x ^ N = z.val at he
    change θ z.val = 1
    rw [← he]
    exact hpow _ _ (he.symm ▸ z.property)
  obtain ⟨χ, hc⟩ := descend _ _ hk
  let μ := χ.comp f
  have hm (x : I) (hx : x ∈ U) : μ x = θ x := hc ⟨x,hx⟩
  have hd (x : I) (hx : x ∈ D) : μ x = 1 := by
    change χ (f x) = 1
    rw [show f x = 1 from (QuotientGroup.eq_one_iff x).mpr hx, map_one]
  refine ⟨μ, ?_, fun u => hd _ ((show P.range ≤ D from le_sup_left) (show P u ∈ P.range from ⟨u,rfl⟩)), ?_, hm⟩
  · apply μ.ker.isOpen_of_mem_nhds (g := 1)
    apply Filter.mem_of_superset ((U.isOpen.inter ht).mem_nhds ⟨U.one_mem, θ.ker.one_mem⟩)
    exact fun z hz => (hm z hz.1).trans hz.2
  · intro x
    rw [← map_pow]
    exact hd _ ((show (powMonoidHom (α := I) N).range ≤ D from le_sup_right) (show x ^ N ∈ (powMonoidHom N).range from ⟨x,rfl⟩))

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.extend_units
#print axioms NumberFieldES.Wang.descend
#print axioms NumberFieldES.Wang.extend_exponent