import Challenge

/-!
# Restriction of the old comparison map to inertia

On the fixing subgroup, the extension by zero in matrixOf
recovers the given matrix. The same automorphism acts on the algebraic
integers before and after restricting scalars to ℚ.
-/

noncomputable section
open CharactersWithLocalConditions WeilDeligneTheory
open FontaineMazurTheory.Automorphy.CMFields

namespace NumberFieldES

variable {k : Fld} {P : Ideal Zb} {ℓ r : ℕ} [Fact ℓ.Prime]
  (R : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ))

theorem matrixOf_restrictScalars (g : Gal(Qb/k)) :
    matrixOf R (g.restrictScalars ℚ) = (R g).val := by
  unfold matrixOf
  exact (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ _

theorem matrixOf_inertia_lift (g : G) (hg : g ∈ LocalInertiaGroup k P) :
    ∃ u ∈ P.inertia Gal(Qb/k), matrixOf R g = (R u).val := by
  let u : Gal(Qb/k) := k.fixingSubgroupEquiv ⟨g, hg.2⟩
  have h : u ∈ P.inertia Gal(Qb/k) := by
    refine Ideal.mem_inertia.mpr ?_
    intro x
    exact Ideal.mem_inertia.mp hg.1 x
  exact ⟨u, h, matrixOf_restrictScalars R u⟩

theorem matrix_gal_pow (g : G) (hg : g ∈ Gal k) (n : ℕ) :
    matrixOf R (g ^ n) = (matrixOf R g) ^ n := by
  let u : Gal(Qb/k) := k.fixingSubgroupEquiv ⟨g, hg⟩
  have he : (u ^ n).restrictScalars ℚ = g ^ n :=
    map_pow (AlgEquiv.restrictScalarsHom ℚ) u n
  rw [← he, matrixOf_restrictScalars R (u ^ n), map_pow, Units.val_pow_eq_pow_val]
  exact congrArg (fun A => A ^ n) (matrixOf_restrictScalars R u).symm

theorem matrix_inertia_pow (g : G) (hg : g ∈ LocalInertiaGroup k P) (n : ℕ) :
    matrixOf R (g ^ n) = (matrixOf R g) ^ n :=
  matrix_gal_pow R g hg.2 n

theorem matrix_gal_mul (g : G) (hg : g ∈ Gal k) (t : G) (ht : t ∈ Gal k) :
    matrixOf R (g * t) = matrixOf R g * matrixOf R t := by
  let u : Gal(Qb/k) := k.fixingSubgroupEquiv ⟨g, hg⟩
  let v : Gal(Qb/k) := k.fixingSubgroupEquiv ⟨t, ht⟩
  have he : (u * v).restrictScalars ℚ = g * t := rfl
  rw [← he, matrixOf_restrictScalars R (u * v), map_mul]
  exact congrArg₂ (· * ·) (matrixOf_restrictScalars R u).symm (matrixOf_restrictScalars R v).symm

theorem matrix_inertia
    (h : (∀ g ∈ P.inertia Gal(Qb/k), ∃ n : ℕ, 0 < n ∧ (R g)^n = 1) ∧
      (∀ g ∈ P.inertia Gal(Qb/k), ∀ t ∈ P.inertia Gal(Qb/k), Commute (R g) (R t)) ∧
      (∀ g ∈ P.inertia Gal(Qb/k), (R g).val.det = 1)) :
    (∀ g ∈ LocalInertiaGroup k P, ∃ n : ℕ, 0 < n ∧ (matrixOf R g)^n = 1) ∧
    (∀ g ∈ LocalInertiaGroup k P, ∀ t ∈ LocalInertiaGroup k P,
      Commute (matrixOf R g) (matrixOf R t)) ∧
    (∀ g ∈ LocalInertiaGroup k P, (matrixOf R g).det = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, hu, hgu⟩ := matrixOf_inertia_lift R g hg
    obtain ⟨n, hn, hp⟩ := h.1 u hu
    refine ⟨n, hn, ?_⟩
    rw [hgu, ← Units.val_pow_eq_pow_val, hp]
    rfl
  · intro g hg t ht
    obtain ⟨u, hu, hgu⟩ := matrixOf_inertia_lift R g hg
    obtain ⟨v, hv, htv⟩ := matrixOf_inertia_lift R t ht
    rw [hgu, htv]
    exact (h.2.1 u hu v hv).map (Units.coeHom _)
  · intro g hg
    obtain ⟨u, hu, hgu⟩ := matrixOf_inertia_lift R g hg
    rw [hgu]
    exact h.2.2 u hu

end NumberFieldES
