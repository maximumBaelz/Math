import GWCyclic

/-!
# The 2-primary defect in the Grunwald–Wang argument

The local condition is that every affine transformation has a fixed
point. Restriction to the kernel of reduction modulo four has cyclic
linear image. Summing the affine orbit over the quotient and multiplying
by its index in the group of units modulo four clears the only
possible factor, namely two. For exponents 0, 1, 2 the whole image is
already cyclic.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace GW

section Transfer
variable {G Q R : Type*} [Group G] [Group Q] [Finite Q] [CommRing R]

/-- Orbit sum for an affine cocycle whose restriction to a kernel is a
coboundary. If all linear parts are 1 modulo the order of Q, the orbit
sum multiplied by the index has a primitive divisible by that order.
The quotient map need not be onto, and G need not be finite. -/
theorem affine_transfer (φ : G →* Q) (χ : G →* Rˣ) (b : G → R)
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ x, b g = x - (χ g).val * x)
    (hdiv : ∀ g, (Nat.card Q : R) ∣ 1 - (χ g).val)
    (i : R) (hi : ∀ g, φ g = 1 → b g = i - (χ g).val * i) :
    ∃ j : R, ∀ g, (Nat.card Q : R) * b g = (Nat.card Q : R) * (j - (χ g).val * j) := by
  classical
  let A (g : G) (z : R) := b g + (χ g).val * z
  have ha (g h : G) (z : R) : A (g*h) z = A g (A h z) := by
    simp only [A, hc, map_mul, Units.val_mul]
    ring
  have he {g h : G} (hh : φ g = φ h) : A g i = A h i := by
    have hz : φ (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, hh, inv_mul_cancel]
    have hk : A (h⁻¹ * g) i = i := by
      unfold A
      rw [hi _ hz, sub_add_cancel]
    calc
      A g i = A (h * (h⁻¹ * g)) i := by rw [mul_inv_cancel_left]
      _ = A h i := by rw [ha, hk]
  let _ : Fintype φ.range := Fintype.ofFinite _
  choose r hr using φ.rangeRestrict_surjective
  let v (u : φ.range) := A (r u) i
  let s := ∑ u, v u
  have hsum (g : G) : s = (Nat.card φ.range : R) * b g + (χ g).val * s := by
    have hact (u : φ.range) : v (φ.rangeRestrict g * u) = A g (v u) := by
      change A _ i = A g (A _ i)
      rw [← ha]
      apply he
      change (φ.rangeRestrict _).val = (φ.rangeRestrict _).val
      rw [hr, map_mul, hr]
    calc
      s = ∑ u : φ.range, v (φ.rangeRestrict g * u) :=
        (Equiv.sum_comp (Equiv.mulLeft (φ.rangeRestrict g)) v).symm
      _ = ∑ u : φ.range, (b g + (χ g).val * v u) := by simp_rw [hact]; rfl
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, Nat.card_eq_fintype_card (α := φ.range)]
  have hv (u : φ.range) : ∃ w : R, v u = i + (Nat.card Q : R) * w := by
    obtain ⟨x,hx⟩ := hl (r u)
    obtain ⟨d,hd⟩ := hdiv (r u)
    refine ⟨d * (x-i),?_⟩
    simp only [v, A, hx]
    rw [← mul_assoc, ← hd]
    ring
  choose w hw using hv
  let j := i + (φ.range.index : R) * ∑ u, w u
  have hj : (Nat.card Q : R) * j = (φ.range.index : R) * s := by
    have hs : s = (Nat.card φ.range : R) * i + (Nat.card Q : R) * ∑ u, w u := by
      unfold s
      simp_rw [hw]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, Nat.card_eq_fintype_card (α := φ.range)]
    unfold j
    rw [hs, ← φ.range.card_mul_index, Nat.cast_mul]
    ring
  refine ⟨j,fun g => ?_⟩
  rw [mul_sub, mul_left_comm (Nat.card Q : R) (χ g).val j, hj, ← φ.range.card_mul_index,
    Nat.cast_mul]
  linear_combination -(φ.range.index : R) * hsum g
end Transfer

theorem units_four_card : Nat.card (ZMod 4)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  decide

/-- The principal units that are 1 modulo four form a cyclic group.
The element 5 has order equal to the full kernel cardinality. -/
theorem cyclic_kernel_four (n : ℕ) (hd : 4 ∣ 2 ^ (n + 2)) :
    IsCyclic (ZMod.unitsMap hd).ker := by
  let f := ZMod.unitsMap hd
  have hf : f.range = ⊤ := MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective hd)
  have hcard : Nat.card f.ker = 2 ^ n := by
    have h := f.ker.card_mul_index
    rw [Subgroup.index_ker, hf, Subgroup.card_top, units_four_card,
      Nat.card_eq_fintype_card (α := (ZMod (2 ^ (n + 2)))ˣ),
      ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two (n+1),
      show 2 - 1 = (1 : ℕ) by rfl, mul_one, pow_succ 2 n] at h
    exact Nat.mul_right_cancel (by decide : 0 < 2) h
  let z : (ZMod (2 ^ (n+2)))ˣ := ZMod.unitOfCoprime 5
    ((by decide : Nat.Coprime 5 2).pow_right _)
  have hz : z ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd, Units.val_one]
    decide
  refine isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨⟨z,hz⟩,?_⟩
  rw [Subgroup.orderOf_mk, ← orderOf_units, hcard]
  exact ZMod.orderOf_five n

/-- Units at any even modulus are odd. -/
theorem even_difference {m : ℕ} [NeZero m] (hm : 2 ∣ m) (x : (ZMod m)ˣ) :
    (2 : ZMod m) ∣ 1 - x.val := by
  have ho : Odd x.val.val := (Nat.Coprime.of_dvd_right hm (ZMod.val_coe_unit_coprime x)).odd_of_right
  obtain ⟨y,hy⟩ := ho
  refine ⟨-(y : ZMod m),?_⟩
  rw [← ZMod.natCast_zmod_val x.val, hy, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

variable {G : Type*} [Group G]

theorem two_large (n : ℕ)
    (χ : G →* (ZMod (2 ^ (n+2)))ˣ) (b : G → ZMod (2 ^ (n+2)))
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i) :
    ∃ i, ∀ g, 2 * b g = 2 * (i - (χ g).val * i) := by
  have hd : 4 ∣ 2 ^ (n + 2) := Nat.pow_dvd_pow 2 (show 2 ≤ n + 2 by omega)
  let φ := (ZMod.unitsMap hd).comp χ
  let _ := cyclic_kernel_four n hd
  have hsub : (χ.domRestrict φ.ker).range ≤ (ZMod.unitsMap hd).ker := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let _ := Subgroup.isCyclic_of_le hsub
  obtain ⟨i,hi⟩ := cyclic _ (χ.domRestrict φ.ker) (fun g => b g.val)
    (fun g h => hc g.val h.val) (fun g => hl g.val)
  have he (g : G) : (Nat.card (ZMod 4)ˣ : ZMod (2 ^ (n+2))) ∣ 1 - (χ g).val := by
    rw [units_four_card, Nat.cast_ofNat]
    exact even_difference (dvd_trans (by decide : 2 ∣ 4) hd) _
  have h := affine_transfer φ χ b hc hl he i (fun g hg => hi ⟨g,hg⟩)
  rw [units_four_card, Nat.cast_ofNat] at h
  exact h

/-- The full 2-primary statement, including the trivial modulus and the
two small cyclic unit groups. -/
theorem two_part_strong (a : ℕ) (χ : G →* (ZMod (2^a))ˣ) (b : G → ZMod (2^a))
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i) :
    ∃ i, ∀ g, (if 8 ∣ 2^a then 2 else 1 : ZMod (2^a)) * b g =
      (if 8 ∣ 2^a then 2 else 1 : ZMod (2^a)) * (i - (χ g).val * i) := by
  by_cases ha : a ≤ 2
  · have hn : ¬ 8 ∣ 2^a := by interval_cases a <;> decide
    let _ := (ZMod.isCyclic_units_two_pow_iff a).mpr ha
    simp only [ite_eq_right hn, one_mul]
    exact cyclic _ χ b hc hl
  · have hd : 8 ∣ 2^a := Nat.pow_dvd_pow 2 (show 3 ≤ a by omega)
    simp only [ite_eq_left hd]
    obtain ⟨n,rfl⟩ : ∃ n, a = n+2 := ⟨a-2, by omega⟩
    exact two_large n χ b hc hl

/-- The weaker assertion with a possibly unrestricted primitive. -/
theorem two_part (a : ℕ) (χ : G →* (ZMod (2^a))ˣ) (b : G → ZMod (2^a))
    (hc : ∀ g h, b (g*h) = b g + (χ g).val * b h)
    (hl : ∀ g, ∃ i, b g = i - (χ g).val * i) :
    ∃ i, ∀ g, (if 8 ∣ 2^a then 2 else 1 : ZMod (2^a)) * b g = i - (χ g).val * i := by
  obtain ⟨i,hi⟩ := two_part_strong a χ b hc hl
  refine ⟨(if 8 ∣ 2^a then 2 else 1 : ZMod (2^a)) * i,fun g => ?_⟩
  rw [hi g]
  ring

end GW
#print axioms GW.two_part_strong
#print axioms GW.affine_transfer
#print axioms GW.cyclic_kernel_four
#print axioms GW.two_part

