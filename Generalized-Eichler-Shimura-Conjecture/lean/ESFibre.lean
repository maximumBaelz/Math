import ESReversing
import ESGeometry
import QExtend01
import ESProfiniteFrob

/-! The exact interface between the geometric input, Brauer calculation and wild inertia. -/
set_option autoImplicit false
open Module ESFrobenius
open scoped TensorProduct
noncomputable section
namespace NumberFieldES.Block

variable {E Ω D S R Γ : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra E Ω] [Group Γ] [Finite Γ]
    [Ring D] [Algebra ℚ D] [Algebra E D] [FiniteDimensional ℚ D] [IsScalarTower ℚ E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R] [Algebra E R] [Algebra ℚ R]

/-- The geometric data on a common special fibre. Here R is an algebra of
operators commuting with D; it need not be the full centralizer. The last
field is the finite-field Tate input for a scalar power of Frobenius. -/
structure Fibre (E Ω D S R Γ : Type) [Field E] [NumberField E] [Field Ω]
    [Algebra E Ω] [Group Γ] [Ring D] [Algebra ℚ D] [Algebra E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Algebra E R] [Algebra ℚ R]
    (H : CSA.{0,0} ℚ) (q : ℕ) where
  d : D →ₐ[ℚ] S
  u : R →ₐ[ℚ] S
  commute : ∀ x y, Commute (d x) (u y)
  rankD : finrank E D = 4
  divD : ∀ x : D, x ≠ 0 → ∃ y, y * x = 1
  divH : ∀ x : H, x ≠ 0 → ∃ y, y * x = 1
  rankH : finrank ℚ H = 4
  r : R →ₐ[E] Mat Ω
  base : Function.Injective (r.toLinearMap.liftBaseChange Ω)
  X : Γ →* R
  inj : Function.Injective X
  det : ∀ x, (r (X x)).det = 1
  j : R
  detj : (r j).det = q
  extension : ∃ k : ℕ, 0 < k ∧ ∀ x : R, Commute x (j ^ k)
  tate : ∀ k : ℕ, 0 < k → j^(2*k) = (q : R)^k →
    Nonempty (S ≃ₐ[ℚ] Matrix (Fin (2 * finrank ℚ E)) (Fin (2 * finrank ℚ E)) H)

/-- Intermediate conclusion of the arithmetic comparison over the real
cyclotomic subfield. This proposition is discharged in the assembly module. -/
def Comparison (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (H : CSA.{0,0} ℚ) (p f : ℕ) : Prop :=
  ∀ (n c : ℕ) (t : E) (ζ : Ω), 2 < n → (n.Prime ∨ n = 4) →
    ((c = 1 ∧ p ∣ n) ∨ (c = p ^ f ∧ (p ∣ n ∨ n ∣ p ^ f + 1))) →
    IsPrimitiveRoot ζ n → algebraMap E Ω t = ζ + ζ⁻¹ →
    ∀ (ha : t^2 - 4 ≠ 0) (hb : -(c : E) ≠ 0),
      ∃ B : CSA.{0,0} E, Nonempty (E ⊗[ℚ] H ≃ₐ[E] B) ∧
        IsBrauerEquivalent (symbolCSA (t^2 - 4) (-(c : E)) ha hb) B

variable {H : CSA.{0,0} ℚ} {p f : ℕ}

set_option maxHeartbeats 900000 in
theorem Fibre.exclude (A : Fibre E Ω D S R Γ H (p^f)) (hp : p.Prime)
    (compare : Comparison E Ω H p f) (x : Γ) (y : R) (c : ℕ)
    (hn : 2 < orderOf x) (hs : (orderOf x).Prime ∨ orderOf x = 4)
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
  obtain ⟨B,⟨e⟩,h⟩ := compare _ _ _ _ hn hs hc hζ ht ha hb
  let C := symbolCSA (t^2 - 4) (-(c : E)) ha hb
  let _ : Algebra ℚ C := Algebra.compHom C (algebraMap ℚ E)
  let _ : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ E)
  let v : C →ₐ[E] R := Q.liftHom
  let cMap := A.u.comp (v.restrictScalars ℚ)
  let i : H →ₐ[ℚ] B := (e.restrictScalars ℚ).toAlgHom.comp Algebra.TensorProduct.includeRight
  have hr : finrank E C = finrank E B := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange, A.rankH]
    exact symbol_rank _ _ ha hb
  exact ESGeometry.noDivision s A.d cMap i (fun x y ↦ A.commute x (v y)) h hr
    A.rankD A.divH A.divD

theorem Fibre.inertia_obstruction (A : Fibre E Ω D S R Γ H (p^f)) (hp : p.Prime)
    (compare : Comparison E Ω H p f) (x y : Γ)
    (hn : if p = 2 then orderOf x = 4 else orderOf x = p) : y*x*y⁻¹ ≠ x⁻¹ := by
  intro he
  have h : 2 < orderOf x ∧ ((orderOf x).Prime ∨ orderOf x = 4) ∧ p ∣ orderOf x := by
    split at hn
    · exact ⟨by omega, .inr hn, by subst p; rw [hn]; decide⟩
    · rw [hn]
      exact ⟨by have := hp.two_le; omega, .inl hp, dvd_refl _⟩
  apply A.exclude hp compare x (A.X y) 1 h.1 h.2.1 (.inl ⟨rfl,h.2.2⟩) (by simpa using A.det y)
  rw [← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.mp he]

theorem Fibre.frobenius_obstruction (A : Fibre E Ω D S R Γ H (p^f)) (hp : p.Prime)
    (compare : Comparison E Ω H p f) (x : Γ)
    (hn : obstructionOrder (orderOf x)) (hc : p ∣ orderOf x ∨ orderOf x ∣ p^f + 1) :
    A.j * A.X x ≠ A.X x⁻¹ * A.j := by
  have h : 2 < orderOf x ∧ ((orderOf x).Prime ∨ orderOf x = 4) := by
    rcases hn with ⟨h1, h2⟩ | h4
    · obtain ⟨k, hk⟩ := h2
      exact ⟨by have := h1.two_le; omega, .inl h1⟩
    · exact ⟨by omega, .inr h4⟩
  exact A.exclude hp compare x A.j (p^f) h.1 h.2 (.inr ⟨rfl,hc⟩) A.detj

variable {G : Type} [Group G]
theorem Fibre.frobenius_group (A : Fibre E Ω D S R Γ H (p^f)) (hp : p.Prime)
    (compare : Comparison E Ω H p f) {Z : Type} [Group Z] (s : GroupExtension Γ G Z)
    (J : G) (ρ : G →* Mat Ω) (hρ : ∀ x, ρ (s.inl x) = A.r (A.X x))
    (hJ : ρ J = A.r A.j) (x : Γ) (hn : obstructionOrder (orderOf x))
    (hc : p ∣ orderOf x ∨ orderOf x ∣ p^f + 1) :
    J * s.inl x * J⁻¹ ≠ s.inl (x⁻¹) := by
  intro he
  apply A.frobenius_obstruction hp compare x hn hc
  apply faithful_base A.r A.base
  rw [map_mul, map_mul, ← hρ, ← hρ, ← hJ, ← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.mp he]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [TopologicalSpace Γ] [DiscreteTopology Γ]

theorem Fibre.local_structure (A : Fibre E Ω D S R Γ H (p^f)) (hp : p.Prime)
    (compare : Comparison E Ω H p f)
    (s : GroupExtension Γ G profiniteZ.{0}) (hπ : Continuous s.rightHom)
    (J : G) (hJ : s.rightHom J = arithmetic) (ρ : G →* Mat Ω)
    (hρ : ∀ x, ρ (s.inl x) = A.r (A.X x)) (hj : ρ J = A.r A.j)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) [IsCyclic (Γ ⧸ P)]
    (htame : ∀ x, QuotientGroup.mk' P (s.conjAct J x) = (QuotientGroup.mk' P x) ^ (p^f)) :
    IsCyclic Γ ∧ ordCompl[p] (Nat.card Γ) ∣ p^f - 1 ∧ IsMulCommutative G ∧
      Nonempty (G ≃ₜ* Γ × profiniteZ.{0}) ∧
      ∃ r : G →* Γ, Continuous r ∧ Function.LeftInverse r s.inl ∧
        r.ker = (Subgroup.zpowers J).topologicalClosure ∧
        IsOpen (r.ker : Set G) ∧ r.ker.index = Nat.card Γ ∧
        IsCyclic (G ⧸ r.ker) ∧ Nonempty ((G ⧸ r.ker) ≃* Γ) := by
  have hi : Function.Injective (ρ.comp s.inl) := by
    intro x y h
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hρ, hρ] at h
    exact A.inj (faithful_base A.r A.base h)
  exact local_group_theorem s hπ J hJ hp ρ hi (fun x ↦ (hρ x).symm ▸ A.det x)
    P hP htame (A.inertia_obstruction hp compare) (A.frobenius_group hp compare s J ρ hρ hj)
end NumberFieldES.Block

#print axioms NumberFieldES.Block.Fibre.local_structure

