import Mathlib

/-!
# Arithmetic Frobenius in a possibly infinite Galois extension

The residue field of the upper prime need not be finite. At each finite
Galois level the Frobenius condition cuts out a closed nonempty set in the
Krull topology. Compactness supplies a single lift valid on the full ring.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace NumberFieldES.Frobenius

open NumberField MulAction
open scoped Pointwise

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] (P : Ideal (𝓞 Ω)) [P.IsMaximal]

/-- Frobenius congruences tested on integers lying in one finite Galois level. -/
def atLevel (L : FiniteGaloisIntermediateField K Ω) : Set Gal(Ω/K) :=
  {σ | ∀ x : 𝓞 Ω, x.val ∈ L.toIntermediateField →
    σ • x - x ^ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) ∈ P}

theorem atLevel_nonempty (L : FiniteGaloisIntermediateField K Ω) :
    (atLevel P L).Nonempty := by
  let _ : NumberField L := NumberField.of_module_finite K L
  let Q : Ideal (𝓞 L) := P.under (𝓞 L)
  have hQ : Q.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective Ω τ
  refine ⟨σ, ?_⟩
  intro x hx
  let y : 𝓞 L := ⟨⟨x.val, hx⟩, (isIntegral_algebraMap_iff (B := Ω)).mp x.property⟩
  have he : algebraMap (𝓞 L) (𝓞 Ω) y = x := rfl
  have hs : algebraMap (𝓞 L) (𝓞 Ω) (τ • y) = σ • x := by
    rw [← hσ]
    apply RingOfIntegers.ext
    change (algebraMap L Ω (AlgEquiv.restrictNormalHom L σ y.val)) = σ x.val
    exact AlgEquiv.restrictNormalHom_apply L.toIntermediateField σ y.val
  have h : τ • y - y ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q := hτ y
  change algebraMap (𝓞 L) (𝓞 Ω) (τ • y - y ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K))) ∈ P at h
  rw [map_sub, map_pow, hs, he, show Q.under (𝓞 K) = P.under (𝓞 K) from
    Ideal.under_under P] at h
  exact h

omit [P.IsMaximal] [NumberField K] [IsGalois K Ω] in
theorem atLevel_closed (L : FiniteGaloisIntermediateField K Ω) :
    IsClosed (atLevel P L) := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  intro σ hσ
  have ho : IsOpen (σ • (L.fixingSubgroup : Set Gal(Ω/K))) :=
    (IntermediateField.fixingSubgroup_isOpen L.toIntermediateField).smul σ
  have hmem : σ ∈ σ • (L.fixingSubgroup : Set Gal(Ω/K)) :=
    ⟨1, L.fixingSubgroup.one_mem, mul_one _⟩
  refine Filter.mem_of_superset (ho.mem_nhds hmem) ?_
  rintro _ ⟨τ, hτ, rfl⟩ hf
  apply hσ
  intro x hx
  have hx' : τ • x = x := by
    apply RingOfIntegers.ext
    exact (mem_fixingSubgroup_iff Gal(Ω/K)).mp hτ x.val hx
  have h := hf x hx
  change (σ * τ) • x - x ^ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) ∈ P at h
  rwa [mul_smul, hx'] at h

/-- The simultaneous congruences give an arithmetic Frobenius lift over
any specified prime, without a choice of section of the residue quotient. -/
theorem exists_at_prime :
    ∃ σ : Gal(Ω/K), ∀ x : 𝓞 Ω,
      σ • x - x ^ Nat.card (𝓞 K ⧸ P.under (𝓞 K)) ∈ P := by
  have hdir : Antitone (atLevel (K := K) P) := by
    intro L L' h σ hσ x hx
    exact hσ x ((FiniteGaloisIntermediateField.le_iff L L').mp h hx)
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (atLevel (K := K) P) hdir.directed_ge (atLevel_nonempty P)
    (fun L => (atLevel_closed P L).isCompact) (atLevel_closed P)
  refine ⟨σ, ?_⟩
  intro x
  exact Set.mem_iInter.mp hσ (FiniteGaloisIntermediateField.adjoin K {x.val}) x
    (FiniteGaloisIntermediateField.subset_adjoin K {x.val} (Set.mem_singleton _))

/-- A lift above any finite place, with precisely the exponent used in
the determinant definition of the local Euler factor. -/
theorem exists_above (K Ω : Type*) [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ (Q : Ideal (𝓞 Ω)) (σ : Gal(Ω/K)), Q.IsMaximal ∧ Q.LiesOver v.asIdeal ∧
      ∀ x : 𝓞 Ω, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ Q := by
  obtain ⟨Q, hQ, hv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S := 𝓞 Ω)
  obtain ⟨σ, hσ⟩ := exists_at_prime (K := K) Q
  rw [← Ideal.over_def Q v.asIdeal] at hσ
  exact ⟨Q, σ, hQ, hv, hσ⟩

end NumberFieldES.Frobenius

namespace NumberFieldES.Frobenius

open NumberField

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    (c : L ≃ₐ[K] Ω) (P : Ideal (𝓞 Ω))

/-- Pull a prime back across an identification of the two Galois closures. -/
abbrev pullPrime : Ideal (𝓞 L) := P.comap (RingOfIntegers.mapAlgEquiv c)

theorem maps_inertia (g : Gal(L/K)) :
    g ∈ (pullPrime c P).inertia Gal(L/K) ↔ c.autCongr g ∈ P.inertia Gal(Ω/K) := by
  let e := RingOfIntegers.mapAlgEquiv c
  have hcomm (x : 𝓞 L) : e (g • x) = (c.autCongr g) • e x := by
    apply RingOfIntegers.ext
    change c (g x.val) = c (g (c.symm (c x.val)))
    rw [AlgEquiv.symm_apply_apply]
  constructor
  · intro hg y
    obtain ⟨x, rfl⟩ := e.surjective y
    have h : e (g • x - x) ∈ P := hg x
    rwa [map_sub, hcomm] at h
  · intro hg x
    change e (g • x - x) ∈ P
    rw [map_sub, hcomm]
    exact hg (e x)

/-- Transport a Frobenius lift from the chosen prime to its pullback. -/
theorem exists_at_pull [NumberField K] [IsGalois K Ω] [P.IsMaximal]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) [P.LiesOver v.asIdeal] :
    ∃ g : Gal(L/K), ∀ x : 𝓞 L,
      g • x - x ^ Ideal.absNorm v.asIdeal ∈ pullPrime c P := by
  obtain ⟨σ, hσ⟩ := exists_at_prime (K := K) P
  rw [← Ideal.over_def P v.asIdeal] at hσ
  obtain ⟨g, rfl⟩ := c.autCongr.surjective σ
  refine ⟨g, ?_⟩
  intro x
  let e := RingOfIntegers.mapAlgEquiv c
  have he : e (g • x) = (c.autCongr g) • e x := by
    apply RingOfIntegers.ext
    change c (g x.val) = c (g (c.symm (c x.val)))
    rw [AlgEquiv.symm_apply_apply]
  change e (g • x - x ^ Ideal.absNorm v.asIdeal) ∈ P
  rw [map_sub, map_pow, he]
  exact hσ (e x)

/-- Inertia is functorial under a change of algebraic closure. -/
def inertiaEquiv :
    (pullPrime c P).inertia Gal(L/K) ≃* P.inertia Gal(Ω/K) where
  toFun g := ⟨c.autCongr g.val, (maps_inertia c P _).mp g.property⟩
  invFun g := ⟨c.autCongr.symm g.val, (maps_inertia c P _).mpr (by
    rw [MulEquiv.apply_symm_apply]
    exact g.property)⟩
  left_inv g := Subtype.ext (c.autCongr.symm_apply_apply g.val)
  right_inv g := Subtype.ext (c.autCongr.apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul c.autCongr g.val h.val)

end NumberFieldES.Frobenius

#print axioms NumberFieldES.Frobenius.inertiaEquiv
#print axioms NumberFieldES.Frobenius.exists_at_prime
#print axioms NumberFieldES.Frobenius.exists_above
#print axioms NumberFieldES.Frobenius.exists_at_pull
