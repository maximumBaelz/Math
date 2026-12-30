import ESOddCentre
import ESLocalTheorem

/-!
# Noncommutation obstructions and the local theorem

The wild case at primes congruent to three modulo four is independent
of the degree of the centre. At odd degree the norm calculation handles
all obstruction orders simultaneously, including the tame cases.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Module NumberField ESFrobenius NumberFieldES.GoodReduction
open scoped TensorProduct
namespace NumberFieldES.Block

variable {E Ω D S R Γ : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra E Ω] [Group Γ] [Finite Γ]
    [Ring D] [Algebra ℚ D] [Algebra E D] [FiniteDimensional ℚ D] [IsScalarTower ℚ E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R] [Algebra E R] [Algebra ℚ R]


variable {p f m : ℕ}

theorem Fibre.exclude_norm (hp : p.Prime) (hi : NormIndex p f m)
    (A : Fibre E Ω D S R Γ (normQuaternion p m hp hi.pos) (p^f))
    (x : Γ) (y : R) (c : ℕ)
    (hs : ((orderOf x).Prime ∧ orderOf x % 4 = 3) ∨ orderOf x = 4)
    (hc : (c = 1 ∧ p ∣ orderOf x) ∨
      (c = p ^ f ∧ (p ∣ orderOf x ∨ orderOf x ∣ p ^ f + 1)))
    (hd : (A.r y).det = c) : y * A.X x ≠ A.X x⁻¹ * y := by
  intro he
  have hn : 2 < orderOf x := by rcases hs with ⟨_,h⟩ | h <;> omega
  have hpos : c ≠ 0 := by
    rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact one_ne_zero
    · exact pow_ne_zero f hp.ne_zero
  obtain ⟨k, hk, hk'⟩ := A.extension
  have hinj := (faithful_base A.r A.base).comp A.inj
  obtain ⟨hj,t,ζ,hζ,ht,ha,Q,_,_,_⟩ :=
    reversing_pair A.r A.base A.X hinj A.det x y A.j (p^f) k c A.detj hk' hpos hd hn he
  obtain ⟨s⟩ := A.tate k hk hj
  have hb : -(c : E) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos)
  let C := symbolCSA (t^2 - 4) (-(c : E)) ha hb
  let H := normQuaternion p m hp hi.pos
  have hC : Nonempty (E ⊗[ℚ] H ≃ₐ[E] C) := hi.isomorphism hp hs hc hζ ht ha hb
  obtain ⟨e⟩ := hC
  let _ : Algebra ℚ C := Algebra.compHom C (algebraMap ℚ E)
  let v : C →ₐ[E] R := Q.liftHom
  let cMap := A.u.comp (v.restrictScalars ℚ)
  let i : H →ₐ[ℚ] C := (e.restrictScalars ℚ).toAlgHom.comp Algebra.TensorProduct.includeRight
  exact ESGeometry.noDivision s A.d cMap i (fun x y ↦ A.commute x (v y))
    (IsBrauerEquivalent.refl C) rfl A.rankD A.divH A.divD

/-- The order is four at 2, and p at every other prime covered here.
There is no restriction on the residue degree or on the centre. -/
theorem Fibre.wild_three_mod_four (hp : p.Prime) (h3 : p = 2 ∨ p % 4 = 3)
    (A : Fibre E Ω D S R Γ (normQuaternion p 1 hp Nat.one_pos) (p^f))
    (x y : Γ) (hn : if p = 2 then orderOf x = 4 else orderOf x = p) : y*x*y⁻¹ ≠ x⁻¹ := by
  intro he
  have hi : NormIndex p f 1 := Or.inl ⟨h3,rfl⟩
  have hs : ((orderOf x).Prime ∧ orderOf x % 4 = 3) ∨ orderOf x = 4 := by
    split at hn
    · exact Or.inr hn
    · rw [hn]
      exact Or.inl ⟨hp,by omega⟩
  have hd : p ∣ orderOf x := by
    split at hn
    · subst p; rw [hn]; decide
    · rw [hn]
  apply A.exclude_norm hp hi x (A.X y) 1 hs (.inl ⟨rfl,hd⟩) (by simpa using A.det y)
  rw [← map_mul, ← map_mul, mul_inv_eq_iff_eq_mul.mp he]

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace Ω] [T2Space Ω]
    [TopologicalSpace Γ] [DiscreteTopology Γ] {M : Type*} [Monoid M]

/-- The local theorem in every odd degree, using the explicit model in
the Tate realization. The fallback H is used only if there are no
possible obstruction orders. -/
theorem Fibre.theorem3_odd (hp : p.Prime) {H : CSA.{0,0} ℚ}
    (A : Fibre E Ω D S R Γ (oddModel p f hp H) (p^f))
    (hE : Odd (finrank ℚ E))
    (π : AbsGal F →* profiniteZ.{0}) (hπ : Continuous π)
    (ρ : AbsGal F →* Mat Ω) (hρc : Continuous ρ)
    (w : π.ker →* Γ) (hw : Function.Surjective w)
    (hwρ : ∀ x : π.ker, ρ x = A.r (A.X (w x)))
    (J : AbsGal F) (hJ : π J = arithmetic) (hj : ρ J = A.r A.j)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) [IsCyclic (Γ ⧸ P)]
    (htame : ∀ x : π.ker, QuotientGroup.mk' P (w (MulAut.conjNormal J x)) =
      (QuotientGroup.mk' P (w x)) ^ (p ^ f))
    (V : AbsGal F →* M) (hV : ∀ g ∈ π.ker, V g = 1 ↔ ρ g = 1)
    (Good : Extension F → Prop) (hnos : LocalReductionCriterion π.ker V Good) :
    (∀ g h, Commute (V g) (V h)) ∧
      Nonempty (inertiaImage π V ≃* Γ) ∧ IsCyclic (inertiaImage π V) ∧
      Nat.card (inertiaImage π V) = Nat.card Γ ∧
      IsCyclic Γ ∧ ordCompl[p] (Nat.card Γ) ∣ p ^ f - 1 ∧
      Nonempty (maximalRealSubfield (CyclotomicField (Nat.card Γ) ℚ) →+* E) ∧
      ∃ L : Extension F, CyclicField L ∧ Nonempty (Gal(L/F) ≃* Γ) ∧
        finrank F L = Nat.card Γ ∧ inertia_surjects π.ker L ∧
        L ⊓ IntermediateField.fixedField π.ker = ⊥ ∧
        π.ker ⊓ L.fixingSubgroup = inertiaKernel π V ∧ Good L := by
  let τ := A.r.toMonoidHom.comp A.X
  have ht : Function.Injective τ := (faithful_base A.r A.base).comp A.inj
  have hsπ := surjective_of_frobenius π hπ J hJ
  obtain ⟨s, hres, _, hτ, hconj⟩ :=
    exact_of_inertia_model π hsπ ρ w hw τ ht hwρ
  have hdisc : TotallyDisconnectedSpace (inertiaQuotient π ρ) :=
    inertiaQuotient_disconnected π hπ ρ (inertiaKernel_closed π hπ ρ hρc) s hres
  have hsc : Continuous s.rightHom := hres.symm ▸ continuous_residue π hπ ρ
  have him : π.ker = (s.rightHom.comp (project π ρ)).ker := by
    rw [hres]
    rfl
  have hJ' : s.rightHom (project π ρ J) = arithmetic := by rw [hres, residue_project, hJ]
  have hi : Function.Injective ((descended π ρ).comp s.inl) := by
    intro x y h
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hτ, hτ] at h
    exact ht h
  have hdet : ∀ x, (descended π ρ (s.inl x)).det = 1 := by
    intro x
    rw [hτ]
    exact A.det x
  have htame' : ∀ x, QuotientGroup.mk' P (s.conjAct (project π ρ J) x) =
      (QuotientGroup.mk' P x) ^ (p ^ f) := by
    intro x
    obtain ⟨x, rfl⟩ := hw x
    rw [hconj]
    exact htame x
  have comparison := oddModel_comparison (Ω := Ω) (f := f) hp hE H
  have h4 := A.inertia_obstruction hp comparison
  have h4j := A.frobenius_group hp comparison s (project π ρ J) (descended π ρ) hτ hj
  obtain ⟨hcyc, hd, hab, _, _, L, hL, hGal, hdeg, hsurj, hint, hker, _, _, hunr⟩ :=
    local_field_theorem s hsc (project π ρ) QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective _) π.ker him _ hJ' hp _ hi hdet P hP htame' h4 h4j
  rw [project, QuotientGroup.ker_mk'] at hker
  have hk : inertiaKernel π ρ = inertiaKernel π V := by
    ext g
    rw [Subgroup.mem_inf, Subgroup.mem_inf, MonoidHom.mem_ker (f := ρ),
      MonoidHom.mem_ker (f := V)]
    exact and_congr_right fun hg => (hV g hg).symm
  have hle : inertiaKernel π ρ ≤ V.ker := by
    rw [hk]
    exact inf_le_right
  let W := QuotientGroup.lift (inertiaKernel π ρ) V hle
  have hcomm (g h : AbsGal F) : Commute (V g) (V h) :=
    (show Commute (project π ρ g) (project π ρ h) from isMulCommutative_iff.mp hab _ _).map W
  have hwV (x : π.ker) : w x = 1 ↔ V x = 1 := by
    rw [hV x x.property, hwρ]
    have hi := (faithful_base A.r A.base).comp A.inj
    exact ⟨fun e => by rw [e, map_one, map_one], fun e => hi (by simpa using e)⟩
  obtain ⟨e⟩ := inertia_image_equiv π V w hw hwV
  have hgood : Good L := (hnos L hL.1).mpr fun g hg hfix =>
    (hV g hg).mpr (hunr g hg hfix)
  exact ⟨hcomm, ⟨e⟩, e.isCyclic.mpr hcyc, Nat.card_congr e.toEquiv, hcyc, hd,
    A.real_embedding, L, hL, hGal, hdeg, hsurj, hint, hker.trans hk, hgood⟩


end NumberFieldES.Block

#print axioms NumberFieldES.Block.Fibre.exclude_norm
#print axioms NumberFieldES.Block.Fibre.wild_three_mod_four
#print axioms NumberFieldES.Block.Fibre.theorem3_odd
