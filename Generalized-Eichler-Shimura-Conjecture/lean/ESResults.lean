import ESReciprocal

/-!
# Number fields, with the dependence on reduction separated

The arithmetic result chooses all the data before any extra geometric
input is supplied. The real-place result requires no such input.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open NumberField Module Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace NumberFieldES
open Conductor Taylor
variable {k : Fld} [NumberField k] {π : CF k} {P : Pair k ℂ} {d : ℕ} {I : Ideal (𝓞 k)}

structure ExactResult (π : CF k) (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) : Prop where
  arithmetic : ArithmeticData π P d I
  eigenvalues : SphericalData π P d I
  endomorphisms : ∃ (D : Type) (_ : DivisionRing D) (_ : CharZero D)
    (_ : Algebra P.E D) (M : Lie.RationalModel P D),
    AlgebraData P d D M ∧ PowerData P D d ∧ (d = 1 → Nonempty (P.E ≃ₐ[P.E] D))
  support : ∀ v : Place k, (¬ GoodReductionAt P.A v ↔ v.asIdeal ∣ I) ∧
    (GoodReductionAt P.A v ↔ (π.f.loc v).Sph)
  reciprocal : ∀ (v : Place k), ¬ v.asIdeal ∣ I →
    ∀ R : P.E[X], Realizes P v R →
    ∃ a s : P.E, P.E.subtype a = (√(v.asIdeal.absNorm : ℝ) : ℂ) * (satI {π} v).sum ∧
    P.E.subtype s = (satI {π} v).prod ∧ R = 1 - C a * X + C (v.asIdeal.absNorm * s) * X^2

theorem ArithmeticData.result (h : ArithmeticData π P d I) (hp : ParallelTwo π)
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {M : Lie.RationalModel P D} (ha : AlgebraData P d D M) : ExactResult π P d I := by
  let _ : NumberField P.E := h.matched.2.2.1
  have supp := h.exactIdeal.bad_iff_dvd h.matched.1
  have sph := good_iff_sph h.matched.1
  refine ⟨h,h.spherical hp,⟨D,_,_,_,M,ha,powers h.matched M,?_⟩,
    fun v => ⟨supp v,sph v⟩,?_⟩
  · intro hd
    exact index_one_field M (hd ▸ h.matched.2.2.2.2.1)
  · intro v hv R hr
    have hg : GoodReductionAt P.A v := by
      by_contra hn
      exact hv ((supp v).mp hn)
    exact full_spherical hp h.matched.1 ((sph v).mp hg) hr

/-- At quaternionic bad places the extra conductor calculation uses only
    potential good reduction from LocalData. -/
def BadData (π : CF k) (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) : Prop :=
  Trivial π → d = 2 → ∀ v : Place k, ¬ GoodReductionAt P.A v →
    (∀ R : P.E[X], (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
      R.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) → R = 1) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 k) ∈ v.asIdeal →
      ¬ p - 1 ∣ 2 * finrank ℚ P.E → orderAt I v = 2)

theorem ArithmeticData.bad (h : ArithmeticData π P d I) (hp : ParallelTwo π)
    (hl : LocalData π P d I) : BadData π P d I := by
  obtain ⟨_,_,_,_,_,_,good,_⟩ := hl
  intro hw h2 v hv
  exact potential_bad hp hw h.matched.1 (good h2 v).1 (h.exactIdeal.2 v)
    ((h.exactIdeal.good_iff h.matched.1 v).not.mp hv)

/-- No extra geometric input for ExactResult. The finite-place refinements
    need models only for the particular pair and only in the index-two case. -/
theorem number_field (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)), ExactResult π P d I ∧
      (GeometryFor π → LocalData π P d I ∧ BadData π P d I) := by
  obtain ⟨P,d,I,h,D,dr,hz,alg,M,ha⟩ := arithmetic π hp
  refine ⟨P,d,I,h.result hp ha,fun geometry => ?_⟩
  let _ : NumberField P.E := h.matched.2.2.1
  have hl := finite_places hp h M
    ⟨fun idx => (geometry P h.matched.1 idx D M).models idx,
     fun idx => (geometry P h.matched.1 idx D M).comparison idx⟩
  exact ⟨hl,h.bad hp hl⟩

theorem with_geometry (G : ExternalGeometry k) (π : CF k) (hp : ParallelTwo π) :
    ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)), ExactResult π P d I ∧
      LocalData π P d I ∧ BadData π P d I := by
  obtain ⟨P,d,I,h,H⟩ := number_field π hp
  exact ⟨P,d,I,h,H (G.apply π)⟩

theorem with_real_place (π : CF k) (hp : ParallelTwo π)
    (τ : k →+* ℂ) (hτ : ComplexEmbedding.IsReal τ) :
    ∃ (P : Pair k ℂ) (I : Ideal (𝓞 k)), ExactResult π P 1 I ∧
      LocalData π P 1 I ∧ BadData π P 1 I := by
  obtain ⟨P,I,h,_,hl,_,_,_,_,_,ha,_⟩ := real_place π hp τ hτ
  exact ⟨P,I,h.result hp ha,hl,h.bad hp hl⟩

end NumberFieldES
#print axioms NumberFieldES.ArithmeticData.result
#print axioms NumberFieldES.number_field
#print axioms NumberFieldES.with_geometry
#print axioms NumberFieldES.with_real_place