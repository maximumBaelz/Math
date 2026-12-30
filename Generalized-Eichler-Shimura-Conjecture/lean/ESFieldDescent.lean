import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Cardinal
namespace NumberFieldES.Conductor

/-- Both embeddings of a countable field into the complex numbers extend
along the same transcendence basis cardinality. -/
private theorem extend_fields {R K L : Type} [Field R] [Field K] [Field L]
    [IsAlgClosed K] [IsAlgClosed L] [Countable R] [Uncountable K] [Uncountable L]
    (f : R →+* K) (g : R →+* L) (h : #K = #L) :
    ∃ σ : K ≃+* L, ∀ r : R, σ (f r) = g r := by
  let : Algebra R K := f.toAlgebra
  let : Algebra R L := g.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have he : #s = #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
      mk_le_aleph0 aleph0_lt_mk,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      mk_le_aleph0 aleph0_lt_mk]
    exact h
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let v : s → K := Subtype.val
  let w : s → L := Subtype.val ∘ e
  have hv : IsTranscendenceBasis R v := hs
  have hw : IsTranscendenceBasis R w := (isTranscendenceBasis_equiv e).mpr ht
  let A := Algebra.adjoin R (Set.range v)
  let B := Algebra.adjoin R (Set.range w)
  let : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  let : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hw
  let d : A ≃ₐ[R] B := hv.1.aevalEquiv.symm.trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K L d.toRingEquiv, fun r => ?_⟩
  change IsAlgClosure.equivOfEquiv K L d.toRingEquiv
      (algebraMap A K (algebraMap R A r)) = algebraMap B L (algebraMap R B r)
  rw [IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_ringEquiv, d.commutes]

theorem descent_trace (E : Subfield ℂ) [NumberField E] (z : ℂ)
    (hz : IsIntegral E z)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a : ℂ) = (a : ℂ)) → σ z = z) :
    ∃ a : E, algebraMap E ℂ a = z := by
  let C := algebraicClosure E ℂ
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  have : Countable C := by
    have he : (C : Set ℂ) = { x | IsAlgebraic E x } := by
      ext x
      exact mem_algebraicClosure_iff
    have hh : (C : Set ℂ).Countable := he.symm ▸ Algebraic.countable E ℂ
    exact hh.to_subtype
  have : Uncountable ℂ := aleph0_lt_mk_iff.mp (by rw [mk_complex]; exact aleph0_lt_continuum)
  let u : C := ⟨z, mem_algebraicClosure_iff'.mpr hz⟩
  let i := algebraMap C ℂ
  have hg : IsGalois E C := IsGalois.mk
  suffices u ∈ Set.range (algebraMap E C) by
    obtain ⟨a,ha⟩ := this
    exact ⟨a, congrArg i ha⟩
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed u).mpr
  intro τ
  obtain ⟨σ, hσ⟩ := extend_fields i (i.comp τ.toRingHom) rfl
  have hE (a : E) : σ (a : ℂ) = (a : ℂ) :=
    (hσ (algebraMap E C a)).trans (congrArg i (τ.commutes a))
  exact i.injective ((hσ u).symm.trans (h σ hE))

end NumberFieldES.Conductor
