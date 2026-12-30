import ESExplicitLocal

/-! Wild obstruction over an arbitrary centre, with unrestricted residue degree. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Module
open scoped TensorProduct
namespace NumberFieldES.Block

variable {E Ω D S R Γ : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra E Ω] [Group Γ] [Finite Γ]
    [Ring D] [Algebra ℚ D] [Algebra E D] [FiniteDimensional ℚ D] [IsScalarTower ℚ E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R] [Algebra E R] [Algebra ℚ R]


variable {a b : ℚ} {p f : ℕ}

theorem Fibre.exclude_small (hp : p.Prime) (haq : a < 0) (hbq : b < 0)
    (A : Fibre E Ω D S R Γ (rationalQuaternion p a b hp haq hbq) (p^f))
    (x : Γ) (y : R) (c : ℕ) (hn : 2 < orderOf x)
    (hs : (orderOf x = 3 ∨ orderOf x = 4) ∨ (p ≤ 5 ∧ orderOf x = 5))
    (hc : (c = 1 ∧ p ∣ orderOf x) ∨
      (c = p ^ f ∧ (p ∣ orderOf x ∨ orderOf x ∣ p ^ f + 1)))
    (hd : (A.r y).det = c) : y * A.X x ≠ A.X x⁻¹ * y := by
  intro he
  have hpos : c ≠ 0 := by
    rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact one_ne_zero
    · exact pow_ne_zero f hp.ne_zero
  obtain ⟨k, hk, hk'⟩ := A.extension
  have hi := (faithful_base A.r A.base).comp A.inj
  obtain ⟨hj,t,ζ,hζ,ht,ha,Q,_,_,_⟩ :=
    reversing_pair A.r A.base A.X hi A.det x y A.j (p^f) k c A.detj hk' hpos hd hn he
  obtain ⟨s⟩ := A.tate k hk hj
  have hb : -(c : E) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos)
  let C := symbolCSA (t^2 - 4) (-(c : E)) ha hb
  let H := rationalQuaternion p a b hp haq hbq
  have hC : Nonempty (E ⊗[ℚ] H ≃ₐ[E] C) := by
    rcases hs with h | ⟨hle,h5⟩
    · exact (rationalPresentation_model p a b).isomorphism hp h hc hζ ht ha hb
    · rw [h5] at hc hζ
      exact isomorphism_five hp hle hc hζ ht ha hb haq hbq
  obtain ⟨e⟩ := hC
  let _ : Algebra ℚ C := Algebra.compHom C (algebraMap ℚ E)
  let v : C →ₐ[E] R := Q.liftHom
  let cMap := A.u.comp (v.restrictScalars ℚ)
  let i : H →ₐ[ℚ] C := (e.restrictScalars ℚ).toAlgHom.comp Algebra.TensorProduct.includeRight
  exact ESGeometry.noDivision s A.d cMap i (fun x y ↦ A.commute x (v y))
    (IsBrauerEquivalent.refl C) rfl A.rankD A.divH A.divD

theorem Fibre.wild_explicit (hp : p.Prime) (haq : a < 0) (hbq : b < 0)
    (A : Fibre E Ω D S R Γ (rationalQuaternion p a b hp haq hbq) (p^f))
    (hle : p ≤ 5) (x y : Γ)
    (hn : if p = 2 then orderOf x = 4 else orderOf x = p) : y*x*y⁻¹ ≠ x⁻¹ := by
  intro he
  have h : (orderOf x = 3 ∨ orderOf x = 4) ∨ (p ≤ 5 ∧ orderOf x = 5) := by
    have := hp.two_le
    split at hn <;> omega
  have hd : p ∣ orderOf x := by
    split at hn
    · subst p; rw [hn]; decide
    · rw [hn]
  apply A.exclude_small hp haq hbq x (A.X y) 1 (by omega) h (.inl ⟨rfl,hd⟩)
    (by simpa using A.det y)
  rw [← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.mp he]

end NumberFieldES.Block
#print axioms NumberFieldES.Block.Fibre.exclude_small
#print axioms NumberFieldES.Block.Fibre.wild_explicit
