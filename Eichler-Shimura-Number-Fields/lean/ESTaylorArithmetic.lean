import ESGlobalA
import TaylorCohomology
import ESConductorIdeal

/-!
# Taylor's Hecke field, norm formula and exact level

All conclusions below keep the input matched pair P and index d. The
dictionary supplies spherical local components via Satake at conductor
zero. The point formula refers to the same Euler product as the matched
pair. Actual finite-field point counts use the explicit Frobenius-count
hypothesis in ESPointCount.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Filter Polynomial IsDedekindDomain UniqueFactorizationMonoid
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace NumberFieldES.Taylor

open NumberFieldES.Conductor

variable {k : Fld} [NumberField k] {π : CF k} {P : Pair k ℂ} {d : ℕ}
  {N I : Ideal (𝓞 k)} {θ : Operators N → ℂ}

/-- The field obtained from both types of Hecke eigenvalue away from N. -/
def heckeField (θ : Operators N → ℂ) : Subfield ℂ := Subfield.closure (Set.range θ)

/-- The smaller generating set consisting just of the T eigenvalues. -/
def tField (θ : Operators N → ℂ) : Subfield ℂ :=
  Subfield.closure (Set.range (fun v : Good N => θ (.inl v)))

omit [NumberField ↥k] in
/-- A Taylor test prime already excludes the zero ideal as a level. -/
theorem level_ne_zero (p : Good N) : N ≠ 0 := by
  intro hn
  apply p.property
  exact (show p.val.asIdeal ∣ (0 : Ideal (𝓞 k)) from dvd_zero _).trans (by rw [hn])

/-- The bound on every local exponent gives divisibility in the ideal
monoid, including primes common to the exact and the ambient level. -/
theorem Matches.exact_dvd (h : Matches N θ π) (hI : ExactIdeal π I) : I ∣ N := by
  by_cases hn : N = 0
  · rw [hn]; exact dvd_zero _
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hI.1 hn, Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ normalizedFactors I
  · have hpr : Prime p := prime_of_normalized_factor p hp
    let v : Place k := ⟨p, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
    obtain ⟨a, ⟨ha, hle⟩, _⟩ := h.2.2 v
    change orderAt I v ≤ Multiset.count v.asIdeal (normalizedFactors N)
    rw [exponent_unique (hI.2 v) ha, HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hn v]
    exact hle
  · rw [Multiset.count_eq_zero_of_notMem hp]
    exact Nat.zero_le _

/-- Transfer the zero Artin exponent to the same isobaric realization
used for Satake. No new local comparison is required. -/
theorem spherical_of_zero (D : MainClauses.ArithmeticGeometry.Dict.OverField k)
    (hu : π.f.Unitary) (hI : ExactIdeal π I) {v : Place k}
    (hz : FormExponent π v 0) : (π.f.loc v).Sph := by
  have hunit : AutomorphicTensorProduct.Unit {π} := by
    intro σ hσ
    rw [Multiset.mem_singleton.mp hσ]
    exact hu
  obtain ⟨Y, hy, _⟩ := D.bijection.2 {π} hunit
  have hs := D.isobaric Y _ hy
  have hc : Y.conductor v = 0 :=
    (hI.order_eq_conductor hs v).symm.trans (exponent_unique (hI.2 v) hz)
  have hsp := ((hs.unramified v (Y.roots v)).mp ⟨hc, rfl⟩).1
  exact hsp π (Multiset.mem_singleton_self _)

theorem Matches.spherical (h : Matches N θ π)
    (D : MainClauses.ArithmeticGeometry.Dict.OverField k) (v : Good N) :
    (π.f.loc v.val).Sph := by
  obtain ⟨_, hi, _⟩ := exact_from_dictionary D π h.1.2.1
  exact spherical_of_zero D h.1.2.1 hi (h.good_exponent v)

/-- All spherical T values suffice for the lower inclusion, since only
finitely many prime ideals divide a nonzero N. -/
theorem Matches.le_of_T (h : Matches N θ π) (hN : N ≠ 0)
    {E L : Subfield ℂ} (ht : TraceField π E) (hL : ∀ v : Good N, θ (.inl v) ∈ L) :
    E ≤ L := by
  apply (ht L).mp
  have hgood : ∀ᶠ v : Place k in cofinite, ¬ v.asIdeal ∣ N := by
    simpa only [eventually_cofinite, not_not] using Ideal.finite_factors hN
  filter_upwards [hgood] with v hv
  have he := hL ⟨v,hv⟩
  rw [(h.2.1 _).1] at he
  exact he

/-- Norm and count formula with the original two cohomological eigenvalues.
The last clause takes the Frobenius point-count formula for B and the
identification of points of its (2/d)-th power with tuples of points. -/
def NormCount (P : Pair k ℂ) (d : ℕ) (θ : Operators N → ℂ)
    (Q : Place k → ℤ[X]) (v : Good N) : Prop :=
  ∃ a s : P.E, P.E.subtype a = θ (.inl v) ∧ P.E.subtype s = θ (.inr v) ∧
    let value := Algebra.norm ℚ (1 - a + v.val.asIdeal.absNorm * s)
    (((Q v.val).eval 1 : ℤ) : ℚ) = value ^ d ∧
    (((Q v.val).eval 1 : ℤ) : ℚ) ^ (2 / d) = value ^ 2 ∧
    ∀ A B : Type, (A ≃ (Fin (2 / d) → B)) → (Nat.card B : ℤ) = (Q v.val).eval 1 →
      (Nat.card A : ℚ) = value ^ 2

theorem Matches.norm_count (h : Matches N θ π) (hd : d = 1 ∨ d = 2)
    {Q : Place k → ℤ[X]} {v : Good N} (hf : TaylorFactor P π d (Q v.val) v.val) :
    NormCount P d θ Q v := by
  obtain ⟨a,s,ha,hs,hq,hh⟩ := hf
  have hm : 2 / d * d = 2 := by rcases hd with rfl | rfl <;> decide
  exact ⟨a,s,ha.trans (h.2.1 v).1.symm,hs.trans (h.2.1 v).2.symm,hq,hh _ hm⟩

/-- Both presentations of the field agree with the actual centre P.E. -/
theorem Matches.fields (h : Matches N θ π) (hN : N ≠ 0)
    (ht : TraceField π P.E) {Q : Place k → ℤ[X]}
    (hc : ∀ v : Good N, NormCount P d θ Q v) :
    P.E = tField θ ∧ P.E = heckeField θ := by
  have h1 : P.E ≤ tField θ := h.le_of_T hN ht fun v => Subfield.subset_closure ⟨v,rfl⟩
  have h2 : tField θ ≤ heckeField θ := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨v,rfl⟩
    exact Subfield.subset_closure ⟨.inl v,rfl⟩
  have h3 : heckeField θ ≤ P.E := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨v,rfl⟩
    cases v with
    | inl v =>
      obtain ⟨a,_,ha,_⟩ := hc v
      rw [← ha]
      exact a.property
    | inr v =>
      obtain ⟨_,s,_,hs,_⟩ := hc v
      rw [← hs]
      exact s.property
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm (h1.trans h2) h3⟩

/-- The simultaneous statement for a fixed pair. The Euler polynomials Q
are precisely the witnesses extracted from MatchedData. -/
theorem Matches.arithmetic_data (h : Matches N θ π)
    (D : MainClauses.ArithmeticGeometry.Dict.OverField k) (ep : EveryPlace)
    (hN : N ≠ 0) (hm : MatchedData π P d) :
    P.E = heckeField θ ∧
    ∃ (I : Ideal (𝓞 k)) (Q : Place k → ℤ[X]),
      ExactIdeal π I ∧ I ∣ N ∧ VarietyIdeal P.A (I ^ (d * Module.finrank ℚ P.E)) ∧
      IsEulerProduct P.A Q ∧ ∀ v : Good N, (π.f.loc v.val).Sph ∧
        TaylorFactor P π d (Q v.val) v.val ∧ NormCount P d θ Q v := by
  obtain ⟨hp, _, _, ht, hd, _, hd12, _, _, _, he, _, _, Q, _, hQ, hlocal⟩ := hm
  obtain ⟨I, hi, _⟩ := exact_from_dictionary D π h.1.2.1
  have hvar := hi.variety_power hd (fun v => (he v).2)
  have hwt := ((ep k).2.1 P π hp).2
  have hf (v : Good N) : (π.f.loc v.val).Sph ∧ TaylorFactor P π d (Q v.val) v.val ∧
      NormCount P d θ Q v := by
    have hs := spherical_of_zero D h.1.2.1 hi (h.good_exponent v)
    obtain ⟨_, _, hR, _, _, hprod, _⟩ := hlocal v.val
    have htay := taylorLocal (ep k).1 hwt h.1.1 (he v.val).1 hs hR hprod
    exact ⟨hs, htay, h.norm_count hd12 htay⟩
  exact ⟨(h.fields hN ht fun v => (hf v).2.2).2, I, Q, hi, h.exact_dvd hi, hvar, hQ, hf⟩

end NumberFieldES.Taylor

#print axioms NumberFieldES.Taylor.Matches.exact_dvd
#print axioms NumberFieldES.Taylor.spherical_of_zero
#print axioms NumberFieldES.Taylor.Matches.fields
#print axioms NumberFieldES.Taylor.Matches.arithmetic_data

