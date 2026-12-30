import ESBadConductor

/-!
# Bad reduction and the support of the exact conductor

The automorphic dictionary tests weight-independent sphericity by the
finite conductor. On the abelian-variety side we compare the two criteria
for trivial inertia on the same full Tate module, away from its residue
characteristic.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField UniqueFactorizationMonoid
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentationsGL (plE)
open scoped Classical

namespace NumberFieldES.Conductor
variable {k : Fld} [NumberField k] {π : CF k} {P : Pair k ℂ} {I : Ideal (𝓞 k)}

theorem ExactIdeal.sph_iff_of_dict (hI : ExactIdeal π I)
    (D : MainClauses.ArithmeticGeometry.Dict.OverField k) (hu : π.f.Unitary) (v : Place k) :
    (π.f.loc v).Sph ↔ orderAt I v = 0 := by
  have ht : AutomorphicTensorProduct.Unit {π} := by
    intro σ hσ
    rw [Multiset.mem_singleton.mp hσ]
    exact hu
  obtain ⟨W,hW,_⟩ := D.bijection.2 {π} ht
  have hs := D.isobaric W _ hW
  rw [hI.order_eq_conductor hs v]
  constructor
  · intro h
    exact ((hs.unramified v (AutomorphicTensorProduct.satI {π} v)).mpr
       ⟨by simpa [AutomorphicTensorProduct.SphI] using h, rfl⟩).1
  · intro hzero
    exact ((hs.unramified v (W.roots v)).mp ⟨hzero, rfl⟩).1 π (Multiset.mem_singleton_self _)

theorem good_iff_sph (hP : Belongs P π) (v : Place k) :
    GoodReductionAt P.A v ↔ (π.f.loc v).Sph := by
  obtain ⟨b, ε, r, ll⟩ := Results.words.2.1.2.2.1
  have forms := (Results.words.2.2.2.2.1 b ε r ll k k (RingEquiv.refl k)).1
  have h := Results.weights_zero_one_iff_abelian_varieties
  have abel := (h.2.1 b ε r ll k).1.2.1
  obtain ⟨ex, loc, _⟩ := h.2.2.2.1 k
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨c⟩ := ex.closure
  obtain ⟨a,ψ,D,W⟩ := abel P.A
  obtain ⟨ρ,hρ⟩ := (W.modular.tate ℓ).1
  have hH := (W.cohomology ℓ ρ hρ).1
  have hchart : MainClauses.ArithmeticGeometry.Field.IsChart (RingEquiv.refl k) c.autCongr := by
    refine ⟨c.toRingEquiv, fun a => c.commutes a, ?_⟩
    intro g z
    change c (g (c.symm (c z))) = c (g z)
    rw [c.symm_apply_apply]
  have hg := (W.places ℓ _ k _ _ hH hchart).2 v
  have hpl : plE (RingEquiv.refl k) v = v := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [(forms.places v).1]
    rfl
  rw [hpl] at hg
  have hu := ((loc P π hP).1 v).1.tate ℓ c (2*a) ρ hρ
  obtain ⟨Q, _, hmax, hover, _⟩ := ex.frobenius v
  exact (hg.1 away Q hmax hover).trans (hu.1 away Q hmax hover).symm

theorem ExactIdeal.good_iff (hI : ExactIdeal π I) (hP : Belongs P π) (v : Place k) :
    GoodReductionAt P.A v ↔ orderAt I v = 0 :=
  (good_iff_sph hP v).trans (hI.sph_iff_of_dict
    (Results.words.2.2.2.2.2.2.2.2.1.2 k) hP.1.1 v)

theorem ExactIdeal.bad_iff_dvd (hI : ExactIdeal π I) (hP : Belongs P π) (v : Place k) :
    ¬ GoodReductionAt P.A v ↔ v.asIdeal ∣ I := by
  rw [hI.good_iff hP]
  change orderAt I v ≠ 0 ↔ v.asIdeal ∣ I
  rw [orderAt, ← Nat.pos_iff_ne_zero, Multiset.count_pos,
    mem_normalizedFactors_iff hI.1, and_iff_right (Ideal.prime_of_isPrime v.ne_bot v.isPrime)]

end NumberFieldES.Conductor
#print axioms NumberFieldES.Conductor.ExactIdeal.bad_iff_dvd
#print axioms NumberFieldES.Conductor.ExactIdeal.sph_iff_of_dict
