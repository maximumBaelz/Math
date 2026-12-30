import ESBrauer

/-!
# Local reciprocity inputs to the cyclotomic comparison

This module separates the local class field theory assumptions from the
specialization to the parameter −c. Arguments of the local Artin symbols
are global elements viewed in the corresponding completion.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open NumberField Ideal
open scoped TensorProduct Classical
namespace NumberFieldES.Brauer

variable {F : Type} [Field F] [NumberField F]

/-- The additive valuation of a nonzero negative integer in a number field. -/
theorem valuation_neg_nat (w : FinitePlace F) {c : ℕ} (hc : 0 < c) :
    multiplicity w.asIdeal (span {-(c : 𝓞 F)}) =
      w.asIdeal.ramificationIdx ℤ * padicValNat (residuePrime w) c := by
  have hp := residuePrime_prime w
  have : w.asIdeal.LiesOver (span {(residuePrime w : ℤ)}) := residuePrime_liesOver w
  have hI : span {(c : ℤ)} ≠ ⊥ := by simpa using hc.ne'
  have hP : span {(residuePrime w : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have hpr : Prime (span {(residuePrime w : ℤ)}) :=
    prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp)
  have h := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hI
    hpr.irreducible w.irreducible w.ne_bot
  rw [map_span, Set.image_singleton, map_natCast, ramificationIdx'_eq_ramificationIdx _ _ hP,
    emultiplicity_span_eq_emultiplicity, Int.natCast_emultiplicity,
    ← padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hc.ne'] at h
  rw [span_singleton_neg, multiplicity, h, ← Nat.cast_mul, ENat.toNat_natCast]

private theorem parity_half (m : ℕ) :
    (if 2 ∣ m then (0 : LocalValue) else half) = m • half := by
  rw [half_mod]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.dvd_iff_mod_eq_zero, h]

section LocalInputs

/-- Restriction of rational Brauer classes to a number field. -/
structure Invariants (F : Type) [Field F] [NumberField F] extends Reciprocity F where
  ratReal : BrauerGroup.{0,0} ℚ → LocalValue
  ratFinite : BrauerGroup.{0,0} ℚ → ℕ → LocalValue
  restrict_real : ∀ (A : CSA.{0,0} ℚ) (A' : CSA.{0,0} F),
    (F ⊗[ℚ] A ≃ₐ[F] A') → ∀ v : InfinitePlace F, v.IsReal →
      inv (cls A') (.inl v) = ratReal (cls A)
  restrict_finite : ∀ (A : CSA.{0,0} ℚ) (A' : CSA.{0,0} F),
    (F ⊗[ℚ] A ≃ₐ[F] A') → ∀ w : FinitePlace F,
      inv (cls A') (.inr w) =
        (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) •
          ratFinite (cls A) (residuePrime w)

/-- The local Artin law for a quadratic extension of arbitrary number fields.
Only values on nonzero global elements are used. At an unramified place
the Frobenius element has order equal to the residue degree. -/
structure QuadraticReciprocity (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Invariants F) where
  artin : Place F → F → Gal(L/F)
  cyclic : ∀ (B : CSA.{0,0} F), Module.finrank F B = 4 →
    ∀ (σ : Gal(L/F)) (i : L →ₐ[F] B) (j : B) (b : F),
      σ ≠ 1 → b ≠ 0 → j * j = algebraMap F B b → (∀ a, j * i a = i (σ a) * j) →
      ∀ v : Place F, I.inv (cls B) v = if artin v b = 1 then 0 else half
  real : ∀ v : InfinitePlace F, v.IsReal →
    (∀ w : InfinitePlace L, w.LiesOver v → w.IsComplex) →
    ∀ b : F, (v.embedding b).re < 0 → artin (.inl v) b ≠ 1
  unramified : ∀ (w : FinitePlace F) (P : Ideal (𝓞 L)), P.IsMaximal →
    P.LiesOver w.asIdeal → P.ramificationIdx (𝓞 F) = 1 →
      ∃ g : Gal(L/F), orderOf g = P.inertiaDeg (𝓞 F) ∧
      ∀ b : 𝓞 F, b ≠ 0 → artin (.inr w) b = g ^ multiplicity w.asIdeal (span {b})

def Invariants.HamiltonAt (I : Invariants F) (p : ℕ) (H : CSA.{0,0} ℚ) : Prop :=
  Module.finrank ℚ H = 4 ∧ I.ratReal (cls H) = half ∧
    ∀ r : ℕ, r.Prime → I.ratFinite (cls H) r = if r = p then half else 0

end LocalInputs

section Specialization
variable {L : Type} [Field L] [NumberField L]
local notation3 "T" => maximalRealSubfield L
variable {I : Invariants (maximalRealSubfield L)}

private theorem cyclic_artin (J : QuadraticReciprocity T L I) (B : CSA.{0,0} T)
    {c : ℕ} (hc : 0 < c) (h : CyclicPresentation L B c) (v : Place T) :
    I.inv (cls B) v = if J.artin v (-(c : T)) = 1 then 0 else half := by
  obtain ⟨hd, σ, i, j, hσ, hj, hi⟩ := h
  exact J.cyclic B hd σ i j _ hσ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hc.ne'))
    (by rw [map_neg, map_natCast]; exact hj) hi v

theorem cyclic_negative_real [IsCMField L] (J : QuadraticReciprocity T L I)
    (B : CSA.{0,0} T) {c : ℕ} (hc : 0 < c) (h : CyclicPresentation L B c)
    (v : InfinitePlace T) (hv : v.IsReal) :
    I.inv (cls B) (.inl v) = half := by
  have hneg : (v.embedding (-(c : T))).re < 0 := by
    rw [map_neg, map_natCast, Complex.neg_re, Complex.natCast_re, neg_lt_zero]
    exact_mod_cast hc
  rw [cyclic_artin J B hc h (.inl v), ite_eq_right (J.real v hv (fun w _ => IsTotallyComplex.isComplex w) _ hneg)]

private theorem frobenius_power [IsCMField L] (g : Gal(L/T)) (m : ℕ) :
    (if g^m = 1 then (0 : LocalValue) else half) =
      if orderOf g = 2 then m • half else 0 := by
  have hg := orderOf_dvd_natCard g
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two] at hg
  rcases (Nat.dvd_prime Nat.prime_two).mp hg with he | he
  · simp [← orderOf_dvd_iff_pow_eq_one, he]
  · simp only [← orderOf_dvd_iff_pow_eq_one, he, ↓reduceIte]
    exact parity_half _

theorem cyclic_negative_unramified [IsCMField L] (J : QuadraticReciprocity T L I)
    (B : CSA.{0,0} T) {c : ℕ} (hc : 0 < c) (h : CyclicPresentation L B c)
    (w : FinitePlace T) (P : Ideal (𝓞 L)) (hP : P.IsMaximal)
    (hw : P.LiesOver w.asIdeal) (hu : P.ramificationIdx (𝓞 T) = 1) :
    I.inv (cls B) (.inr w) = if P.inertiaDeg (𝓞 T) = 2 then
      (w.asIdeal.ramificationIdx ℤ * padicValNat (residuePrime w) c) • half else 0 := by
  obtain ⟨g, hg, hpow⟩ := J.unramified w P hP hw hu
  have he := hpow (-(c : 𝓞 T)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hc.ne'))
  rw [valuation_neg_nat w hc] at he
  have he' : J.artin (.inr w) (-(c : T)) =
      g ^ (w.asIdeal.ramificationIdx ℤ * padicValNat (residuePrime w) c) := by simpa using he
  simp only [cyclic_artin J B hc h (.inr w), he', frobenius_power, hg]

/-- Specialization supplies both local formulas used by the comparison. -/
def QuadraticReciprocity.toLocalTheory (J : QuadraticReciprocity T L I) : LocalTheory L where
  toReciprocity := I.toReciprocity
  ratReal := I.ratReal
  ratFinite := I.ratFinite
  restrict_real := I.restrict_real
  restrict_finite := I.restrict_finite
  cyclic_real := fun hcm B _ => @cyclic_negative_real L _ _ I hcm J B _
  cyclic_unramified := fun hcm B _ => @cyclic_negative_unramified L _ _ I hcm J B _

end Specialization

/-- Arithmetic hypotheses independent of roots of unity, conductor and
Frobenius congruences. They include the specified rational quaternion. -/
def ClassFieldInput (p : ℕ) (H : CSA.{0,0} ℚ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ I : Invariants F, I.HamiltonAt p H ∧
    ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra.IsQuadraticExtension F L],
      Nonempty (QuadraticReciprocity F L I)

/-- The arithmetic interface required by the local theorem. -/
theorem ClassFieldInput.localTheory {p : ℕ} {H : CSA.{0,0} ℚ} (h : ClassFieldInput p H)
    (n : ℕ) (hn : 2 < n) :
    ∃ I : LocalTheory (CyclotomicField n ℚ), I.HamiltonAt p H := by
  let L := CyclotomicField n ℚ
  have : NeZero n := ⟨by omega⟩
  have : IsCyclotomicExtension {n} ℚ L := CyclotomicField.isCyclotomicExtension n ℚ
  have : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {n}) ⟨n, rfl, hn⟩
  obtain ⟨I, ih, j⟩ := h (maximalRealSubfield L)
  obtain ⟨J⟩ := j L
  exact ⟨J.toLocalTheory, ih⟩

end NumberFieldES.Brauer

#print axioms NumberFieldES.Brauer.valuation_neg_nat
#print axioms NumberFieldES.Brauer.cyclic_negative_unramified
#print axioms NumberFieldES.Brauer.ClassFieldInput.localTheory
