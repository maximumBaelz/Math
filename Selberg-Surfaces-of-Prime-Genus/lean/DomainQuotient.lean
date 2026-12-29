import DomainGap
import DomainVolume
import ModularIndex

/-! The quotient measure of the principal modular surface. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set MeasureTheory UpperHalfPlane CongruenceSubgroup Real

abbrev PrincipalQuotient (N : ℕ) := Quotient (MulAction.orbitRel (Gamma N) ℍ)

def quotientArea (N : ℕ) : Measure (PrincipalQuotient N) :=
  (area N).map (Quotient.mk (MulAction.orbitRel (Gamma N) ℍ))

variable {N : ℕ} {s : Set ℍ}

theorem quotientArea_characterization (hn : 2 < N) :
    QuotientMeasureEqMeasurePreimage (volume : Measure ℍ) (quotientArea N) :=
  (region_fundamental hn).quotientMeasureEqMeasurePreimage_quotientMeasure

/-- Every fundamental domain gives the same measure on Γ(N) ∖ ℍ. -/
theorem quotientArea_map (hn : 2 < N) (hs : IsFundamentalDomain (Gamma N) s volume) :
    (volume.restrict s).map (Quotient.mk (MulAction.orbitRel (Gamma N) ℍ)) = quotientArea N :=
  hs.quotientMeasure_eq volume (region_fundamental hn)

theorem domain_measure (hn : 2 < N) (hs : IsFundamentalDomain (Gamma N) s volume) :
    IsFiniteMeasure (volume.restrict s) ∧ NeZero (volume.restrict s) := by
  let : NeZero N := ⟨by omega⟩
  have he : volume.restrict s univ = area N univ := by
    rw [area, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact hs.measure_eq (region_fundamental hn)
  exact ⟨⟨he.trans_lt (measure_lt_top _ _)⟩, ⟨Measure.measure_univ_pos.mp
    ((Measure.measure_univ_pos.mpr (NeZero.ne (area N))).trans_eq he.symm)⟩⟩

theorem quotientArea_univ (hn : 2 < N) :
    (quotientArea N).real univ = Nat.card (Sheets N) * (π / 3) := by
  have hm : Measurable (Quotient.mk (MulAction.orbitRel (Gamma N) ℍ)) :=
    measurable_quotient_mk' (s := MulAction.orbitRel (Gamma N) ℍ)
  rw [measureReal_def,quotientArea,Measure.map_apply hm MeasurableSet.univ,preimage_univ]
  exact area_formula hn

/-- Hyperbolic area of the principal modular surface at every level N > 2. -/
theorem quotientArea_product (hn : 2 < N) :
    (quotientArea N).real univ = π / 6 * (N : ℝ)^3 *
      ∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)^2) := by
  rw [quotientArea_univ hn,sheets_formula hn]
  ring

end Fill.Surface
