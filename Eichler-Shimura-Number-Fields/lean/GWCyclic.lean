import Mathlib

/-!
The cyclic-image case of the Grunwald–Wang cocycle argument.
The pointwise condition makes b constant on the fibres of χ.
We then use one lift of a generator of χ(G).
-/
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace GW

variable {G : Type*} [Group G]

theorem eq_of_image_eq (N : ℕ) [NeZero N]
    (χ : G →* (ZMod N)ˣ) (b : G → ZMod N)
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i)
    {x y : G} (h : χ x = χ y) : b x = b y := by
  obtain ⟨i, hi⟩ := hl (x * y⁻¹)
  have he : χ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [he, Units.val_one, one_mul, sub_self] at hi
  calc
    b x = b (x * y⁻¹ * y) := by rw [inv_mul_cancel_right]
    _ = b y := by rw [hc, hi, he, Units.val_one, one_mul, zero_add]

theorem cyclic (N : ℕ) [NeZero N]
    (χ : G →* (ZMod N)ˣ) (b : G → ZMod N)
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i)
    [IsCyclic χ.range] : ∃ i, ∀ g, b g = i - (χ g).val * i := by
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic χ.range)
  obtain ⟨x, rfl⟩ := χ.rangeRestrict_surjective r
  obtain ⟨i, hi⟩ := hl x
  have hpow (n : ℕ) : b (x ^ n) = i - (χ (x ^ n)).val * i := by
    induction n with
    | zero =>
      obtain ⟨j, hj⟩ := hl 1
      simpa using hj
    | succ n ih =>
      rw [pow_succ, hc, ih, hi, map_mul, Units.val_mul]
      ring
  refine ⟨i, fun g => ?_⟩
  have hm : χ.rangeRestrict g ∈ Subgroup.zpowers (χ.rangeRestrict x) := by
    rw [hr]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr hm
  have he : χ g = χ (x ^ n) := by
    rw [map_pow]
    exact (congrArg Subtype.val hn).symm
  rw [eq_of_image_eq N χ b hc hl he, hpow, he]

end GW
#print axioms GW.cyclic
