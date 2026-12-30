import ESParameterBridge
import ESPotentialTate

/-!
# Good reduction for arbitrary number fields in a fixed algebraic closure

The geometric place clause applies in a chart over the algebraic closure
of the rationals. Transport the ring of integers, prime and inertia subgroup
along the chart to recover the covariant Tate criterion.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.GoodReduction

open NumberField Matrix
open CharactersWithLocalConditions (Fld Qb Zb)
open MainClauses.AbelianCuspForms (Tate AbelianVariety GaloisGroup)
open MainClauses.ArithmeticGeometry (dual inverseTranspose)
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open AutomorphicRepresentationsGL (plE)

variable {K : Type} [Field K] [NumberField K] {ℓ n : ℕ} [Fact ℓ.Prime]

omit [NumberField K] in
private theorem dual_one_iff {R : GaloisGroup K →* GL (Fin n) (PadicAlgCl ℓ)}
    {g : GaloisGroup K} : dual R g = 1 ↔ R g = 1 := by
  change inverseTranspose _ _ (R g) = 1 ↔ _
  constructor
  · intro e
    have ht : ((R g)⁻¹).valᵀ = 1 := congrArg Units.val e
    have he : ((R g)⁻¹).val = 1 := by
      rw [← transpose_transpose ((R g)⁻¹).val, ht, transpose_one]
    exact inv_eq_one.mp (Units.ext he)
  · intro h
    rw [h, map_one]

theorem good_iff_absolute {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} {k : Fld} [NumberField k] (σ : k ≃+* K)
    (θ : Gal(Qb/k) ≃* GaloisGroup K)
    (hθ : MainClauses.ArithmeticGeometry.Field.IsChart σ θ)
    (forms : MainClauses.ArithmeticGeometry.Model.Forms r σ)
    (abel : Modularity ε r K) {B : AbelianVariety K}
    {ρ : GaloisGroup K →* GL (Fin n) (PadicAlgCl ℓ)} (hρ : IsTate B ρ)
    {v : Place K} (away : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (P : Ideal (𝓞 (AlgebraicClosure K))) [P.IsMaximal] [P.LiesOver v.asIdeal] :
    GoodReductionAt B v ↔ ∀ g ∈ P.inertia (GaloisGroup K), ρ g = 1 := by
  obtain ⟨a, ψ, D, W⟩ := abel B
  have hdim : n = 2 * a := by
    obtain ⟨T, hT, _⟩ := hρ
    exact hT.symm.trans ((W.modular.tate ℓ).2 T)
  subst n
  have hH := (W.cohomology ℓ ρ hρ).1
  have hg := (W.places ℓ _ k _ _ hH hθ).2 v
  obtain ⟨J, hj, hj'⟩ := hθ
  let e := RingOfIntegers.mapRingEquiv J
  let Q : Ideal Zb := P.comap e
  have hm : Q.IsMaximal := by unfold Q e; infer_instance
  have hσ := (forms.places v).1
  have hv : (ℓ : 𝓞 k) ∉ (plE σ v).asIdeal := by
    rwa [hσ, Ideal.mem_comap, map_natCast]
  have hov : Q.LiesOver (plE σ v).asIdeal := by
    rw [Ideal.liesOver_iff, hσ, Ideal.over_def P v.asIdeal]
    ext z
    change algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) (RingOfIntegers.mapRingEquiv σ z) ∈ P ↔
      e (algebraMap (𝓞 k) Zb z) ∈ P
    have he : e (algebraMap (𝓞 k) Zb z) =
        algebraMap (𝓞 K) (𝓞 (AlgebraicClosure K)) (RingOfIntegers.mapRingEquiv σ z) :=
      RingOfIntegers.ext (hj z.val)
    rw [he]
  have hi (g : Gal(Qb/k)) : g ∈ Q.inertia Gal(Qb/k) ↔ θ g ∈ P.inertia (GaloisGroup K) := by
    have he (z : Zb) : e (g • z) = θ g • e z := RingOfIntegers.ext (hj' g z.val).symm
    constructor
    · intro h y
      obtain ⟨z, rfl⟩ := e.surjective y
      have hx : e (g • z - z) ∈ P := h z
      rwa [map_sub, he] at hx
    · intro h z
      change e (g • z - z) ∈ P
      rw [map_sub, he]
      exact h _
  rw [hg.1 hv Q hm hov]
  constructor
  · intro h g hgi
    obtain ⟨u, rfl⟩ := θ.surjective g
    exact dual_one_iff.mp (h u ((hi u).mpr hgi))
  · intro h g hgi
    exact dual_one_iff.mpr (h (θ g) ((hi g).mp hgi))

/-- A criterion for the original covariant Tate matrices over ℚℓ. -/
theorem good_iff_tate {B : AbelianVariety K} (T : Tate ℓ B)
    {v : Place K} (away : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (P : Ideal (𝓞 (AlgebraicClosure K))) [P.IsMaximal] [P.LiesOver v.asIdeal] :
    GoodReductionAt B v ↔ ∀ g ∈ P.inertia (GaloisGroup K), T.ρ g = 1 := by
  obtain ⟨b, ε, r, ll⟩ := Results.words.2.1.2.2.1
  have choices := (Results.words.2.2.2.2.2.1 b ε r ll K).2
  obtain ⟨k, hK, ⟨σ⟩⟩ := choices.1
  obtain ⟨θ, hθ⟩ := choices.2.1 k σ
  have forms := (Results.words.2.2.2.2.1 b ε r ll k K σ).1
  have abel := (Results.weights_zero_one_iff_abelian_varieties.2.1 b ε r ll K).1.2.1
  let ι := algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
  let R := (Matrix.GeneralLinearGroup.map ι).comp T.ρ
  have hR : IsTate B R := ⟨T, rfl, fun _ => rfl⟩
  rw [good_iff_absolute σ θ hθ forms abel hR away P]
  refine forall_congr' fun g => forall_congr' fun _ => ?_
  constructor
  · intro h
    apply Units.ext
    apply Matrix.map_injective ι.injective
    change (R g).val = (Matrix.GeneralLinearGroup.map ι (1 : GL (Fin T.N) ℚ_[ℓ])).val
    rw [h, map_one]
  · intro h
    rw [MonoidHom.comp_apply, h, map_one]

/-- A finite extension can be tested in the same algebraic closure as
the base field. -/
theorem good_iff_common {Ω : Type} [Field Ω] [Algebra K Ω]
    (c : Ω ≃ₐ[K] AlgebraicClosure K) {B : AbelianVariety K} (T : Tate ℓ B)
    {v : Place K} (away : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (P : Ideal (𝓞 Ω)) [P.IsMaximal] [P.LiesOver v.asIdeal] :
    GoodReductionAt B v ↔ ∀ g ∈ P.inertia Gal(Ω/K), T.ρ (c.autCongr g) = 1 := by
  let Q := Frobenius.pullPrime c.symm P
  have hmax : Q.IsMaximal := by unfold Q Frobenius.pullPrime; infer_instance
  have hov : Q.LiesOver v.asIdeal := by unfold Q Frobenius.pullPrime; infer_instance
  rw [good_iff_tate T away Q]
  constructor
  · intro h g hg
    apply h
    rw [Frobenius.maps_inertia]
    have he : c.symm.autCongr (c.autCongr g) = g := c.autCongr.symm_apply_apply g
    rwa [he]
  · intro h g hg
    have ht := h (c.symm.autCongr g) ((Frobenius.maps_inertia c.symm P g).mp hg)
    have he : c.autCongr (c.symm.autCongr g) = g := c.autCongr.apply_symm_apply g
    rwa [he] at ht

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.good_iff_absolute
#print axioms NumberFieldES.GoodReduction.good_iff_tate
#print axioms NumberFieldES.GoodReduction.good_iff_common