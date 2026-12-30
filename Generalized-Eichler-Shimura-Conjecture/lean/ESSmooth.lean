import Challenge

/-!
# Local inertia and smooth Weil–Deligne representations

The definitions used here are those of the original global comparison interface.
The proof uses the finite number of embeddings of a finite subextension of ℚ̄.
-/

noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory

namespace NumberFieldES
variable {k : Fld} {P : Ideal Zb}

/-- Multiplying a Frobenius lift on the left by inertia preserves the
Frobenius congruence. Cancelling the original lift puts inertia in WW. -/
theorem inertia_mem_WW (F : G) (hf : IsFrob k P F⁻¹) :
    ∀ g ∈ LocalInertiaGroup k P, g ∈ WW k P := by
  intro g hg
  have hi : ∀ x : Zb, g • x - x ∈ P := Ideal.mem_inertia.mp hg.1
  have hprod : IsFrob k P (g * F⁻¹) := by
    refine ⟨(Gal k).mul_mem hg.2 hf.1, ?_⟩
    intro x
    rw [mul_smul]
    simpa only [sub_add_sub_cancel] using P.add_mem (hi (F⁻¹ • x)) (hf.2 x)
  have hleft : g * F⁻¹ ∈ WW k P := Subgroup.subset_closure hprod
  have hright : F⁻¹ ∈ WW k P := Subgroup.subset_closure hf
  simpa using (WW k P).mul_mem hleft ((WW k P).inv_mem hright)

/-- A positive power fixes a finite subextension pointwise, whether or
not that subextension is stable under the given automorphism. -/
lemma pow_mem_Gal (N : Fld) [FiniteDimensional ℚ N] (g : G) :
    ∃ n : ℕ, 0 < n ∧ g ^ n ∈ Gal N := by
  let f : ℕ → (N →ₐ[ℚ] Qb) := fun i => (g ^ i).toAlgHom.comp N.val
  obtain ⟨i, j, hij, he⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  refine ⟨j - i, Nat.sub_pos_of_lt hij, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_⟩
  intro x hx
  apply (g ^ i).injective
  change ((g ^ i) * (g ^ (j - i))) x = (g ^ i) x
  rw [← pow_add, Nat.add_sub_of_le hij.le]
  exact DFunLike.congr_fun he.symm ⟨x, hx⟩

theorem smooth_power_general {E : Type} [Field E] {r : ℕ}
    (V : WeilDeligneRep₂ k P E r) (w : WW k P)
    (h : w.val ∈ LocalInertiaGroup k P) :
    ∃ n : ℕ, 0 < n ∧ V.ρ (w ^ n) = 1 := by
  obtain ⟨N, hN, hs⟩ := V.smooth
  obtain ⟨n, hn, hnN⟩ := pow_mem_Gal N w.val
  refine ⟨n, hn, hs (w ^ n) ?_ ?_⟩
  · rw [Subgroup.coe_pow]
    exact (LocalInertiaGroup k P).pow_mem h n
  · rw [Subgroup.coe_pow]
    exact hnN

theorem smooth_power {ℓ : ℕ} [Fact ℓ.Prime]
    (V : WeilDeligneRep₂ k P (PadicAlgCl ℓ) 2) (w : WW k P)
    (h : w.val ∈ LocalInertiaGroup k P) :
    ∃ n : ℕ, 0 < n ∧ V.ρ (w ^ n) = 1 :=
  smooth_power_general V w h

end NumberFieldES

