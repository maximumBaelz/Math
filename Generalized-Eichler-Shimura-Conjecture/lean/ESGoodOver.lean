import ESNeronCriterion
import ESAllPrimeInertia
import ESTateTransport
import ESCyclicBridge

/-!
# Corollary 5 for the geometric good-reduction predicate

The good-reduction criterion is derived from the gln abelian-variety
clauses. The Galois actions on geometric torsion, and consequently the
kernels of the full Tate representations, commute with base change.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.GoodReduction
open CategoryTheory NumberField Matrix Module
open MainClauses.AbelianCuspForms (AbelianVariety IsBaseChange Tate)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)

variable {K : Type} [Field K] [NumberField K] (B : AbelianVariety K)
    (A : InertiaData.{0,0} K)

/-- The given inertia quotients are images of full Tate modules, with
an auxiliary prime chosen separately at each finite place. -/
structure TateImages where
  ℓ : Place K → ℕ
  [prime : ∀ v, Fact (ℓ v).Prime]
  away : ∀ v, (ℓ v : 𝓞 K) ∉ v.asIdeal
  T : ∀ v, Tate (ℓ v) B
  action : ∀ v (g : Inertia (A.prime v)), A.action v g = 1 ↔ (T v).ρ g.val = 1

attribute [instance] TateImages.prime

private theorem exists_tate {F : Type} [Field F] [NumberField F]
    (C : AbelianVariety F) (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (Tate ℓ C) := by
  obtain ⟨b, ε, r, ll⟩ := Results.words.2.1.2.2.1
  obtain ⟨a,ψ,D,W⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.1 b ε r ll F).1.2.1 C
  obtain ⟨ρ,T,_⟩ := (W.modular.tate ℓ).1
  exact ⟨T⟩

/-- A finite field extension and an arbitrary model of the base change. -/
theorem everywhere_good_iff (H : TateImages B A)
    {L : Extension K} [FiniteDimensional K L] [NumberField L] {C : AbelianVariety L}
    {pr : C.X.left ⟶ B.X.left} (bc : IsBaseChange (algebraMap K L) B.X C.X pr) :
    (∀ w : Place L, GoodReductionAt C w) ↔ A.UnramifiedAfter L := by
  obtain ⟨c⟩ := Frobenius.closure_choice K L
  rw [A.unramified_iff_all_primes L (H := fun v => GL (Fin (H.T v).N) ℚ_[H.ℓ v])
    (fun v => (H.T v).ρ) H.action]
  have step (v : Place K) (w : Place L) (Q : Ideal (𝓞 (AlgebraicClosure K)))
      [Q.IsMaximal] [Q.LiesOver w.asIdeal] (hov : Q.under (𝓞 K) = v.asIdeal) :
      GoodReductionAt C w ↔
      ∀ u : L.fixingSubgroup, L.fixingSubgroupEquiv u ∈ Q.inertia Gal(AlgebraicClosure K/L) →
        (H.T v).ρ u.val = 1 := by
    have haway : (H.ℓ v : 𝓞 L) ∉ w.asIdeal := by
      have ha := H.away v
      rw [← hov, ← Ideal.under_under (B := 𝓞 L), ← Ideal.over_def Q w.asIdeal] at ha
      change algebraMap (𝓞 K) (𝓞 L) (H.ℓ v) ∉ w.asIdeal at ha
      rwa [map_natCast] at ha
    obtain ⟨U⟩ := exists_tate C (H.ℓ v)
    rw [good_iff_common c U haway Q]
    constructor
    · intro h u hu
      exact (base_change_tate bc c (H.T v) U u).mpr (h _ hu)
    · intro h g hg
      obtain ⟨u, rfl⟩ := L.fixingSubgroupEquiv.surjective g
      exact (base_change_tate bc c (H.T v) U u).mp (h _ hg)
  constructor
  · intro h v Q hQ hov
    have hp : (Q.under (𝓞 L)).IsPrime := by infer_instance
    have hn : Q.under (𝓞 L) ≠ ⊥ := by
      intro hz
      apply v.ne_bot
      rw [← hov, ← Ideal.under_under (B := 𝓞 L), hz]
      apply eq_bot_iff.mpr
      intro z hz'
      apply Ideal.mem_bot.mpr
      apply RingOfIntegers.ext
      apply (algebraMap K L).injective
      rw [show (0 : 𝓞 K).val = 0 from rfl, map_zero]
      exact congrArg RingOfIntegers.val (show algebraMap (𝓞 K) (𝓞 L) z = 0 from hz')
    let w : Place L := ⟨Q.under (𝓞 L), hp, hn⟩
    have hq : Q.LiesOver w.asIdeal := (Ideal.liesOver_iff _ _).mpr rfl
    exact (step v w Q hov).mp (h w)
  · intro h w
    obtain ⟨Q,hQ,hv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral w.asIdeal
      (S := 𝓞 (AlgebraicClosure K))
    let v := w.under (𝓞 K)
    have hov : Q.under (𝓞 K) = v.asIdeal := by
      rw [← Ideal.under_under (B := 𝓞 L), ← Ideal.over_def Q w.asIdeal]
      rfl
    exact (step v w Q hov).mpr (h _ _ hQ hov)

/-- Good reduction of the abelian variety over a finite extension. -/
def GoodOver (L : Extension K) : Prop :=
  ∃ (_ : NumberField L) (C : AbelianVariety L) (pr : C.X.left ⟶ B.X.left),
    IsBaseChange (algebraMap K L) B.X C.X pr ∧ ∀ w : Place L, GoodReductionAt C w

/-- The existence of base changes is the only geometric construction
needed in the direction from trivial inertia to good reduction. -/
def HasBaseChanges : Prop :=
  ∀ L : Extension K, FiniteDimensional K L →
    ∃ (C : AbelianVariety L) (pr : C.X.left ⟶ B.X.left),
      IsBaseChange (algebraMap K L) B.X C.X pr

theorem geometric_criterion (H : TateImages B A) (bc : HasBaseChanges B) :
    A.ReductionCriterion (GoodOver B) := by
  intro L hL
  constructor
  · rintro ⟨hF,C,pr,hp,hg⟩
    exact (everywhere_good_iff B A H hp).mp hg
  · intro hu
    let hF := NumberField.of_module_finite K L
    obtain ⟨C,pr,hp⟩ := bc L hL
    exact ⟨hF,C,pr,hp,(everywhere_good_iff B A H hp).mpr hu⟩

/-- The lower bound needs no existence theorem for base changes.
It is unconditional on all the local comparison and class field inputs. -/
theorem divisor_of_good_extension (H : TateImages B A)
    {L : Extension K} [FiniteDimensional K L] (h : GoodOver B L) :
    A.M₀ ∣ finrank K L := by
  obtain ⟨hF,C,pr,hp,hg⟩ := h
  exact A.M₀_dvd_degree ((everywhere_good_iff B A H hp).mp hg)

theorem geometric_corollary5 {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (bc : HasBaseChanges B)
    (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput)
    (gw : GrunwaldWang K) :
    (∀ n ∈ GoodDegrees (GoodOver B), A.M₀ ∣ n) ∧
    (∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧
      (finrank K L = A.M₀ ∨ (8 ∣ A.M₀ ∧ finrank K L = 2 * A.M₀))) ∧
    (¬ 8 ∣ A.M₀ → IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀) :=
  A.corollary5_of_fibres models theory gw (geometric_criterion B A H bc)

theorem geometric_corollary5_rational {E : Type} [Field E] [NumberField E]
    (H : TateImages B A) (bc : HasBaseChanges B)
    (models : ∀ v ∈ A.bad, GeometricPlace E A v)
    (theory : ∀ v hv, (models v hv).BrauerInput)
    (hE : finrank ℚ E = 1) (gw : GrunwaldWang K) :
    A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀ :=
  A.rational_of_fibres models theory hE gw (geometric_criterion B A H bc)

end NumberFieldES.GoodReduction

#print axioms NumberFieldES.GoodReduction.geometric_criterion
#print axioms NumberFieldES.GoodReduction.divisor_of_good_extension
#print axioms NumberFieldES.GoodReduction.geometric_corollary5
#print axioms NumberFieldES.GoodReduction.geometric_corollary5_rational

#print axioms NumberFieldES.GoodReduction.everywhere_good_iff