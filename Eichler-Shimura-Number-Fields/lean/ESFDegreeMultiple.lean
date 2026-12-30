import Challenge
/-! The exponent of arithmetic Frobenius is divisible by the local residue degree. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix NumberField PadicHodge LocalCorrespondence
open MainClauses.ArithmeticGeometry.Place MainClauses.ArithmeticGeometry.Ring
open scoped Classical
namespace NumberFieldES.Ramification

private theorem norm_bound {X Y : Type} [NormedField X] [NormedField Y] (r : X →+* Y)
    (hc : Continuous r) {t : X} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) {x : X}
    (hx : ‖x‖ ≤ 1) : ‖r x‖ ≤ 1 := by
  by_contra! hh
  have hpos : 0 < ‖r t‖ := by
    rw [norm_pos_iff,← map_zero r]
    exact r.injective.ne (norm_pos_iff.mp ht)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / ‖r t‖) hh
  have hsmall : ‖x^n * t‖ < 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt ht'
  have hb : ‖r (x^n * t)‖ < 1 := by
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    simpa only [Function.comp_def,map_zero,map_pow] using (hc.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsmall)
  rw [map_mul,map_pow,norm_mul,norm_pow] at hb
  exact (not_lt.mpr hb.le) ((div_lt_iff₀ hpos).mp hn)

private theorem order_argument {p f : ℕ} [Fact p.Prime] (R : Type)
    [Field R] [Finite R] [CharP R p] (h : ∀ y : R, y ^ p ^ f = y) :
    ∃ a : ℕ, 0 < a ∧ Nat.card R = p ^ a ∧ a ∣ f := by
  let := Fintype.ofFinite R
  let := ZMod.algebra R p
  refine ⟨Module.finrank (ZMod p) R,Module.finrank_pos,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  · rw [← FiniteField.orderOf_frobeniusAlgHom]
    apply orderOf_dvd_of_pow_eq_one
    ext x
    rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card,AlgHom.one_apply]
    exact h x

variable {x : LF} {p n f : ℕ} [Fact p.Prime] {g : Γ p}
    {K : PadicCoeffField p} {R : Gal(x.Kb/x.K) →* GL (Fin n) (Qp p)}
    {e : x.Kb ≃+* Qp p} {ρ : LRep p n}

theorem degree_multiple (above : (p : 𝓞 x.F) ∈ x.v.asIdeal)
    (read : IsLocalGaloisReading R e K ρ) (hg : g ∈ K.fixingSubgroup)
    (hf : HasDegree g f 0) :
    ∃ a : ℕ, 0 < a ∧ Ideal.absNorm x.v.asIdeal = p ^ a ∧ a ∣ f := by
  let r : x.K →+* Qp p := e.toRingHom.comp (algebraMap _ _)
  let l : 𝓞 x.F →+* x.K :=
    (FinitePlace.embedding x.v).comp (algebraMap _ x.F)
  have ht : ‖l p‖ < 1 := (FinitePlace.norm_lt_one_iff_mem x.F x.v _).mpr above
  have ht' : 0 < ‖l p‖ := by
    rw [norm_pos_iff]
    intro he
    have h := congrArg r he
    rw [map_zero,map_natCast,map_natCast] at h
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero h
  have hb (z : 𝓞 x.F) : ‖r (l z)‖ ≤ 1 :=
    norm_bound r read.continuous ht' ht (FinitePlace.norm_le_one x.F x.v z)
  have hm (z : 𝓞 x.F) (hz : ‖r (l z)‖ < 1) : z ∈ x.v.asIdeal := by
    by_contra hn
    have hu : ‖l z‖ = 1 := (FinitePlace.norm_eq_one_iff_notMem x.F x.v z).mpr hn
    have hi := norm_bound r read.continuous ht' ht
      (show ‖(l z)⁻¹‖ ≤ 1 by rw [norm_inv,hu,inv_one])
    have hp : 0 < ‖r (l z)‖ := by
      rw [norm_pos_iff,← map_zero r]
      exact r.injective.ne (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
    rw [map_inv₀,norm_inv] at hi
    exact (not_lt.mpr hi) (one_lt_inv₀ hp |>.mpr hz)
  let S := 𝓞 x.F ⧸ x.v.asIdeal
  let : Field S := Ideal.Quotient.field x.v.asIdeal
  have hzero : (p : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk x.v.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr above
  let : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hzero
  apply order_argument (p := p) S
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_pow]
  apply Ideal.Quotient.eq.mpr
  apply hm
  have he : g (r (l z)) = r (l z) := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
    ((read.range _).mpr ⟨l z,rfl⟩)
  have H := hf _ (hb z)
  rw [he,pow_zero,pow_one,norm_sub_rev] at H
  rwa [map_sub,map_pow,map_sub,map_pow]

end NumberFieldES.Ramification

