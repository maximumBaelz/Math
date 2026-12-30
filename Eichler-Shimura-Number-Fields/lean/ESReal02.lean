import ESDeter04

/-!
A self-dual rank-two system has a real coefficient embedding. The
real-or-CM dichotomy from the correspondence then gives total reality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Filter
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical ComplexConjugate

namespace ESDeter

variable {K : Type} [Field K] [NumberField K]

theorem inverse_pair {s : Multiset ℂ} (hc : s.card = 2) (ho : s.prod = 1) :
    s.map (·⁻¹) = s := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hc
  have he : a * b = 1 := by simpa using ho
  simp [inv_eq_of_mul_eq_one_right he, inv_eq_of_mul_eq_one_left he]
  exact Multiset.cons_swap b a 0

omit [NumberField K] in
theorem real_embedding_of_bar_isogenous {P : Pair K ℂ} (h : P.Isogenous P.bar) :
    ComplexEmbedding.IsReal P.E.subtype := by
  obtain ⟨f, hf, -, -, he⟩ := h
  have hφ : ∀ e, conj (P.φ e) = P.φ e := by
    intro e
    exact (he e e (e.property.2 f hf)).symm
  have hsub : P.E ≤ ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨e, rfl⟩
    exact hφ e
  apply ComplexEmbedding.isReal_iff.mpr
  apply RingHom.ext
  intro x
  exact hsub x.property

theorem bar_isogenous_of_selfdual (corresp : CorrespondenceFinite K)
    {P : Pair K ℂ} {w : WeightForm K} (hw : Matches P w)
    (hs : ∀ᶠ v in cofinite, (w.α v).map (·⁻¹) = w.α v) :
    P.Isogenous P.bar := by
  obtain ⟨e, he⟩ := corresp.bijection
  obtain ⟨w', hw'⟩ := Quot.exists_rep (e (Quot.mk _ P.bar))
  have hb := (he P.bar w').mp hw'.symm
  have hi := corresp.dual P w w' hw hb
  have hq : e (Quot.mk _ P) = e (Quot.mk _ P.bar) := by
    rw [(he P w).mpr hw, ← hw']
    apply Quot.sound
    filter_upwards [hs, hi] with v hs' hi'
    exact hs'.symm.trans hi'.symm
  let S : Setoid (Pair K ℂ) := ⟨Pair.Isogenous, corresp.equivalence⟩
  exact @Quotient.exact _ S P P.bar (e.injective hq)

theorem totally_real_of_selfdual (corresp : CorrespondenceFinite K)
    {P : Pair K ℂ} {w : WeightForm K} (hw : Matches P w)
    (hs : ∀ᶠ v in cofinite, (w.α v).map (·⁻¹) = w.α v) :
    IsTotallyReal P.E := by
  rcases (corresp.centre P).2 with h | h
  · exact h
  · exact (IsTotallyComplex.complexEmbedding_not_isReal P.E.subtype
      (real_embedding_of_bar_isogenous (bar_isogenous_of_selfdual corresp hw hs))).elim

theorem totally_real {k : Fld} [NumberField k] (corresp : CorrespondenceFinite k)
    (forms : Forms) {π : CF k} (hp : NumberFieldES.ParallelTwo π)
    (hone : TrivialCentral π) {P : Pair k ℂ} (hm : Belongs P π) :
    IsTotallyReal P.E := by
  obtain ⟨w, hw⟩ := ((forms k).2.1 π).mp (NumberFieldES.weight_one hp)
  have hmatch := ((forms k).2.2 w π hw).2.2 P
  apply totally_real_of_selfdual corresp (hmatch.mpr hm)
  filter_upwards [sat_card forms hp, hone, hw.2] with v hc ho he
  rw [← he]
  exact inverse_pair hc ho

end ESDeter
end
