import ESComparison
import ESInertiaQuotient
import ESLocalField

/-!
# The local theorem from a common fibre and a Galois representation

The quotient by the inertia kernel, the exact sequence and the section are
constructed in the proof. The arithmetic input consists of the common-fibre
data, local invariant theory, and the usual tame Frobenius action.
The full statement also takes the good reduction criterion as input.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Module NumberField ESFrobenius NumberFieldES.GoodReduction NumberFieldES.Brauer

namespace NumberFieldES.Block

/-- A lift of the arithmetic generator already forces a continuous residue
map from a compact group to be surjective. -/
theorem surjective_of_frobenius {B : Type} [Group B] [TopologicalSpace B] [CompactSpace B]
    (π : B →* profiniteZ.{0}) (hπ : Continuous π)
    (J : B) (hJ : π J = arithmetic) : Function.Surjective π := by
  have hle : Subgroup.zpowers arithmetic.{0} ≤ π.range :=
    Subgroup.zpowers_le.mpr ⟨J, hJ⟩
  have hcl : IsClosed (π.range : Set profiniteZ.{0}) := (isCompact_range hπ).isClosed
  exact fun x => closure_minimal hle hcl (arithmetic_dense x)

variable {E Ω D S R Γ : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra E Ω] [Group Γ] [Finite Γ]
    [Ring D] [Algebra ℚ D] [Algebra E D] [FiniteDimensional ℚ D] [IsScalarTower ℚ E D]
    [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R] [Algebra E R] [Algebra ℚ R]

omit [FiniteDimensional ℚ D] [IsScalarTower ℚ E D] in
/-- The trace of an inertia generator determines the real cyclotomic
subfield. Orders one and two have cyclotomic degree one. -/
theorem Fibre.real_embedding [IsCyclic Γ] {H : CSA.{0,0} ℚ} {q : ℕ}
    (A : Fibre E Ω D S R Γ H q) :
    Nonempty (maximalRealSubfield (CyclotomicField (Nat.card Γ) ℚ) →+* E) := by
  let n := Nat.card Γ
  let L := CyclotomicField n ℚ
  have hn0 : 0 < n := Nat.card_pos
  let _ : NeZero n := ⟨hn0.ne'⟩
  have hcyc : IsCyclotomicExtension {n} ℚ L := CyclotomicField.isCyclotomicExtension n ℚ
  by_cases hn : 2 < n
  · obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Γ)
    have hi := (faithful_base A.r A.base).comp A.inj
    obtain ⟨t, ζ, hz, ht, _⟩ := cyclotomic_trace A.r A.base A.X hi A.det x
    have hζ : IsPrimitiveRoot ζ n := by
      change IsPrimitiveRoot ζ (Nat.card Γ)
      rwa [← hx]
    have hl := IsCyclotomicExtension.zeta_spec n ℚ L
    obtain ⟨_, _, ι, _⟩ := ESRealCyclotomic.realSubfieldEmbedding hn hζ ht hl
    exact ⟨ι⟩
  · have hr : finrank ℚ L = 1 := by
      rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hn0)]
      rcases (show n = 1 ∨ n = 2 by omega) with h | h <;> rw [h] <;> decide
    obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr hr
    exact ⟨(algebraMap ℚ E).comp (e.symm.toRingHom.comp (maximalRealSubfield L).subtype)⟩

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace Ω] [T2Space Ω]
    [TopologicalSpace Γ] [DiscreteTopology Γ]
    {a b : ℚ} {ha : a ≠ 0} {hb : b ≠ 0} {p f : ℕ}

/-- Theorem 3 up to the geometric good-reduction criterion.
Here π encodes the action on the residue field, w identifies the finite
inertia image with Γ, and ρ is the given two-dimensional representation.
The output includes an actual cyclic field extension, its inertia action
and the precise subgroup fixing it. -/
theorem Fibre.local_theorem (A : Fibre E Ω D S R Γ (symbolCSA a b ha hb) (p ^ f))
    (hp : p.Prime)
    (hlocal : ∀ n : ℕ, 2 < n → ∃ I : LocalTheory (CyclotomicField n ℚ),
      I.HamiltonAt p (symbolCSA a b ha hb))
    (π : AbsGal F →* profiniteZ.{0}) (hπ : Continuous π)
    (ρ : AbsGal F →* Mat Ω) (hρc : Continuous ρ)
    (w : π.ker →* Γ) (hw : Function.Surjective w)
    (hwρ : ∀ x : π.ker, ρ x = A.r (A.X (w x)))
    (J : AbsGal F) (hJ : π J = arithmetic) (hj : ρ J = A.r A.j)
    (P : Subgroup Γ) [P.Normal] (hP : IsPGroup p P) [IsCyclic (Γ ⧸ P)]
    (htame : ∀ x : π.ker, QuotientGroup.mk' P (w (MulAut.conjNormal J x)) =
      (QuotientGroup.mk' P (w x)) ^ (p ^ f)) :
    IsCyclic Γ ∧ ordCompl[p] (Nat.card Γ) ∣ p ^ f - 1 ∧
      Nonempty (maximalRealSubfield (CyclotomicField (Nat.card Γ) ℚ) →+* E) ∧
      IsMulCommutative (inertiaQuotient π ρ) ∧
      (∀ g h, Commute (ρ g) (ρ h)) ∧
      Nonempty (inertiaQuotient π ρ ≃ₜ* Γ × profiniteZ.{0}) ∧
      ∃ L : Extension F, CyclicField L ∧ Nonempty (Gal(L/F) ≃* Γ) ∧
        finrank F L = Nat.card Γ ∧ inertia_surjects π.ker L ∧
        L ⊓ IntermediateField.fixedField π.ker = ⊥ ∧
        π.ker ⊓ L.fixingSubgroup = inertiaKernel π ρ ∧
        L.fixingSubgroup =
          (Subgroup.zpowers (project π ρ J)).topologicalClosure.comap (project π ρ) ∧
        ∀ g ∈ π.ker, g ∈ L.fixingSubgroup → ρ g = 1 := by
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
  have comparison := comparison_of_local_theory E Ω (f := f) hp hlocal
  have h4 := A.inertia_obstruction hp comparison
  have h4j := A.frobenius_group hp comparison s (project π ρ J) (descended π ρ) hτ hj
  obtain ⟨hcyc, hd, hab, hcomm, he, L, hL, hGal, hdeg, hsurj, hint, hker, _, hfix, hunr⟩ :=
    local_field_theorem s hsc (project π ρ) QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective _) π.ker him _ hJ' hp _ hi hdet P hP htame' h4 h4j
  rw [project, QuotientGroup.ker_mk'] at hker
  exact ⟨hcyc, hd, A.real_embedding, hab, hcomm, he, L, hL, hGal, hdeg, hsurj,
    hint, hker, hfix, hunr⟩

section FullAction

variable {M : Type*} [Monoid M]

/-- Local Néron–Ogg–Shafarevich input for the full Tate representation.
The condition is uniform over all finite extensions of the local field. -/
def LocalReductionCriterion (I : Subgroup (AbsGal F)) (V : AbsGal F →* M)
    (Good : Extension F → Prop) : Prop :=
  ∀ L : Extension F, FiniteDimensional F L →
    (Good L ↔ ∀ g ∈ I, g ∈ L.fixingSubgroup → V g = 1)

omit [CharZero F] [Finite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] in
/-- A faithful model for the action of inertia computes its actual image. -/
theorem inertia_image_equiv (π : AbsGal F →* profiniteZ.{0}) (V : AbsGal F →* M)
    (w : π.ker →* Γ) (hw : Function.Surjective w)
    (hker : ∀ x : π.ker, w x = 1 ↔ V x = 1) :
    Nonempty (inertiaImage π V ≃* Γ) := by
  let u := inertiaMap π V
  have he : u.ker = w.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hker]
    constructor
    · intro h
      exact congrArg (fun y : inertiaImage π V => (y.val : M)) h
    · intro h
      exact Subtype.ext (Units.ext h)
  let e := QuotientGroup.quotientKerEquivOfSurjective u (MonoidHom.rangeRestrict_surjective _)
  let d := QuotientGroup.quotientKerEquivOfSurjective w hw
  exact ⟨(e.symm.trans (QuotientGroup.quotientMulEquivOfEq he)).trans d⟩

/-- The local result for the full action V. The two-dimensional block detects
the inertia kernel, so V factors through the quotient proved abelian above.
The reduction criterion is used only after constructing the field. -/
theorem Fibre.theorem3 (A : Fibre E Ω D S R Γ (symbolCSA a b ha hb) (p ^ f))
    (hp : p.Prime)
    (hlocal : ∀ n : ℕ, 2 < n → ∃ I : LocalTheory (CyclotomicField n ℚ),
      I.HamiltonAt p (symbolCSA a b ha hb))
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
  obtain ⟨hcyc, hd, hreal, hab, _, _, L, hL, hGal, hdeg, hsurj, hint, hker, _, hunr⟩ :=
    A.local_theorem hp hlocal π hπ ρ hρc w hw hwρ J hJ hj P hP htame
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
    hreal, L, hL, hGal, hdeg, hsurj, hint, hker.trans hk, hgood⟩

end FullAction

end NumberFieldES.Block

#print axioms NumberFieldES.Block.Fibre.real_embedding
#print axioms NumberFieldES.Block.Fibre.local_theorem
#print axioms NumberFieldES.Block.inertia_image_equiv
#print axioms NumberFieldES.Block.Fibre.theorem3