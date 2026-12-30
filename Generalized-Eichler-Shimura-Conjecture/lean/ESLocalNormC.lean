import ESHenselPairsC
import ESIntDiscB
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
open ValuativeRel IsLocalRing
open scoped NNReal
namespace NumberFieldES.ResidueNorm

theorem via_local {ℓ : ℕ} [hl : Fact ℓ.Prime] (L : Type) [Field L] [CharZero L]
    [Algebra ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] L] {P : Prop}
    (h : ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R]
        [Algebra R L] [IsFractionRing R L] [IsIntegrallyClosed R]
        [Finite (ResidueField R)] [CharP (ResidueField R) ℓ], P) : P := by
  let := spectralNorm.nontriviallyNormedField ℚ_[ℓ] L
  let := spectralNorm.normedAlgebra ℚ_[ℓ] L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[ℓ]
  let : ProperSpace L := FiniteDimensional.proper ℚ_[ℓ] L
  let v : Valuation L ℝ≥0 := NormedField.valuation
  let : ValuativeRel L := .ofValuation v
  let : v.Compatible := .ofValuation _
  have hlt : valuation L (ℓ : L) < 1 := by
    rw [(ValuativeRel.isEquiv (valuation L) v).lt_one_iff_lt_one]
    change ‖(ℓ : L)‖₊ < 1
    rw [← NNReal.coe_lt_coe,coe_nnnorm, NNReal.coe_one,
        ← map_natCast (algebraMap ℚ_[ℓ] L), norm_algebraMap' L,Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt)
  let : IsNontrivial L := ⟨⟨valuation L (ℓ : L), by simp [hl.out.ne_zero],hlt.ne⟩⟩
  let : IsValuativeTopology L := IsValuativeTopology.of_mem_nhds_zero_iff_vle v
    (fun {s} => (NormedField.toValued (K := L)).is_topological_valuation s)
  let : IsNonarchimedeanLocalField L := {}
  let : HenselianLocalRing 𝒪[L] :=
    { is_henselian := fun f hf a ha hd =>
        HenselianRing.is_henselian (I := 𝓂[L]) f hf a ha (hd.map _) }
  let : CharP 𝓀[L] ℓ := by
    apply (CharP.charP_iff_prime_eq_zero hl.out).mpr
    rw [← map_natCast (residue 𝒪[L]),residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff]
    apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
    simpa using hlt
  exact h 𝒪[L]

end NumberFieldES.ResidueNorm
#print axioms NumberFieldES.ResidueNorm.via_local

namespace NumberFieldES.TateAction
theorem norm_away {ℓ n c : ℕ} [Fact ℓ.Prime] (hn : 2<n) (hd : ¬ℓ ∣ n) (hc : ¬ℓ ∣ c)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {E : Subfield ℂ} {t : E}
    (hs : (t : ℂ) = ζ + ζ⁻¹)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] L]
    [Algebra E L] : ∃ a b : L, a^2 + a*b*algebraMap E L t + b^2 = -(c : L) := by
  apply ResidueNorm.via_local (ℓ := ℓ) L
  intro R _ _ _ _ _ _ _ _
  obtain ⟨ht,hne,hdiv⟩ := int_disc hn hζ hs
  obtain ⟨s,hs'⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral R (algebraMap E L t) from ht.algebraMap.tower_top)
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show IsIntegral R (algebraMap E L ((n:E)^2 / (4-t^2))) from hdiv.algebraMap.tower_top)
  have hx : (4 - s^2)*y = (n : R)^2 := by
    apply IsFractionRing.injective R L
    rw [map_mul, hy, map_sub, map_pow,hs', map_ofNat, ← map_pow,
      ← map_ofNat (algebraMap E L) 4, ← map_sub, ← map_mul, mul_div_cancel₀ _ hne]
    simp
  have hunit (m : ℕ) (hm : ¬ℓ ∣ m) : IsUnit (m : R) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rwa [map_natCast,ne_eq,CharP.cast_eq_zero_iff _ ℓ]
  have hu : IsUnit (4-s^2) := isUnit_of_mul_isUnit_left (y := y) (by
    rw [hx]; exact (hunit n hd).pow _)
  obtain ⟨a,b,he⟩ := ResidueNorm.hensel_repr s (-(c:R)) hu (hunit c hc).neg
  refine ⟨algebraMap R L a,algebraMap R L b,?_⟩
  simpa only [map_add,map_mul,map_natCast,map_pow,map_neg,hs'] using
    congrArg (algebraMap R L) he

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.norm_away

