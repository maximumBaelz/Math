import DomainIndex
import DomainBoundary

/-! A fundamental region for Γ(N) and its hyperbolic area. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set Filter MeasureTheory UpperHalfPlane ModularGroup CongruenceSubgroup
open scoped Pointwise ENNReal

instance modularCountable : Countable G :=
  Function.Injective.countable (f := fun g : G => fun i j => g i j)
    (fun a b h => Matrix.SpecialLinearGroup.ext a b fun i j => congrFun (congrFun h i) j)

variable {N : ℕ}

/-- An interior point determines both its sheet and the translating group element. -/
theorem tile_unique (hn : 2 < N) {q r : Sheets N} {g : G} (hg : g ∈ Gamma N)
    {z : ℍ} (hz : q.out • z ∈ fdo) (hw : g • z ∈ tile r) : q = r ∧ g = 1 := by
  have he : r.out * g = q.out ∨ r.out * g = -q.out := by
    have h := eq_one_or_neg_one_of_mem_fdo_mem_fd (g := r.out * g * q.out⁻¹) hz (by
      rw [mul_smul,inv_smul_smul,mul_smul]
      exact hw)
    simpa only [mul_inv_eq_iff_eq_mul,neg_mul,one_mul] using h
  have hm : r.out⁻¹ * q.out ∈ signedGamma N := by
    rcases he with h | h
    · left
      rwa [← h,inv_mul_cancel_left]
    · right
      rwa [← mul_neg,← h,inv_mul_cancel_left]
  have hrq : r = q := (Quotient.out_eq r).symm.trans
    ((QuotientGroup.eq.mpr hm).trans (Quotient.out_eq q))
  subst r
  refine ⟨rfl, ?_⟩
  rcases he with h | h
  · exact mul_left_cancel (h.trans (mul_one _).symm)
  · have eg : g = -1 := mul_left_cancel (h.trans (by rw [mul_neg,mul_one]))
    exact (neg_one_not_mem_gamma hn (eg ▸ hg)).elim

theorem tile_aedisjoint (hn : 2 < N) :
    Pairwise (fun q r : Sheets N => AEDisjoint volume (tile q) (tile r)) := by
  intro q r hqr
  apply measure_mono_null _ (smul_fd_sdiff_fdo_null q.out)
  rintro z ⟨hq,hr⟩
  refine ⟨hq,fun hz => hqr (tile_unique hn (q := q) (r := r) (Gamma N).one_mem hz ?_).1⟩
  rwa [one_smul]

/-- The closed sheets intersect translates by Γ(N) only along a null set. -/
theorem region_fundamental (hn : 2 < N) :
    IsFundamentalDomain (Gamma N) (region N) volume := by
  let : NeZero N := ⟨by omega⟩
  refine IsFundamentalDomain.mk'' (measurableSet_region N).nullMeasurableSet ?_ ?_ ?_
  · refine Eventually.of_forall fun z => ?_
    obtain ⟨g,hg,q,hq⟩ := cover N z
    exact ⟨⟨g,hg⟩,mem_iUnion.mpr ⟨q,hq⟩⟩
  · intro g hg
    have hnull : volume (⋃ q : Sheets N, ((fun z : ℍ => q.out • z) ⁻¹' (fd \ fdo))) = 0 :=
      measure_iUnion_null fun q => smul_fd_sdiff_fdo_null q.out
    apply measure_mono_null _ hnull
    rintro z ⟨hw,hz⟩
    obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    obtain ⟨r,hr⟩ := mem_iUnion.mp (mem_smul_set_iff_inv_smul_mem.mp hw)
    refine mem_iUnion.mpr ⟨q,hq,fun ho => ?_⟩
    have h := tile_unique hn (q := q) (r := r) ((Gamma N).inv_mem g.property) ho hr
    exact hg (inv_eq_one.mp (Subtype.ext h.2))
  · exact fun g => (measurePreserving_smul (g.val.mapGL ℝ) volume).quasiMeasurePreserving

/-- The area is the projective index times the area of the modular region. -/
theorem area_univ (hn : 2 < N) :
    area N univ = (Nat.card (Sheets N) : ℝ≥0∞) * volume fd := by
  let : NeZero N := ⟨by omega⟩
  let := Fintype.ofFinite (Sheets N)
  rw [area, Measure.restrict_apply_univ, region, measure_iUnion₀ (tile_aedisjoint hn)
    (fun q => (measurableSet_tile q).nullMeasurableSet), tsum_fintype]
  simp [tile_vol, Nat.card_eq_fintype_card]

/-- Invariant integrals computed with `area N` do not depend on the chosen region. -/
theorem area_integral_eq (hn : 2 < N) {s : Set ℍ}
    (hs : IsFundamentalDomain (Gamma N) s volume) {f : ℍ → ℝ}
    (hf : ∀ g ∈ Gamma N, ∀ z, f (g • z) = f z) :
    (∫ z, f z ∂area N) = ∫ z in s, f z := by
  exact (region_fundamental hn).setIntegral_eq hs (fun g => hf g.val g.property)

theorem area_eq_covolume (hn : 2 < N) :
    area N univ = covolume (Gamma N) ℍ volume := by
  rw [area, Measure.restrict_apply_univ]
  exact ((region_fundamental hn).covolume_eq_volume volume).symm

end Fill.Surface
