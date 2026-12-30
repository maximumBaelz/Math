import ESTateTower

/-!
# A common finite layer for the full Tate modules

A good reduction model over a finite extension kills inertia on all
geometric torsion of order prime to the residue characteristic. This
gives finite images with open kernels on one chosen inertia group.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix CategoryTheory Filter
open MainClauses.AbelianCuspForms (AbelianVariety Tate IsBaseChange)
open MainClauses.ArithmeticGeometry.AbelGeometry (PotentiallyGoodAt)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open scoped Classical Pointwise
namespace NumberFieldES.GoodReduction
variable {K : Type} [Field K] [NumberField K] {v : Place K}
  {B : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]

theorem full_tate_exists (B : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (Tate ℓ B) := by
  obtain ⟨b, ε, r, ll⟩ := Results.words.2.1.2.2.1
  obtain ⟨a,ψ,D,W⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.1 b ε r ll K).1.2.1 B
  obtain ⟨ρ,T,_⟩ := (W.modular.tate ℓ).1
  exact ⟨T⟩

theorem good_cofinite (B : AbelianVariety K) : ∀ᶠ v in cofinite, GoodReductionAt B v := by
  obtain ⟨b, ε, r, ll⟩ := Results.words.2.1.2.2.1
  obtain ⟨a,ψ,D,W⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.1 b ε r ll K).1.2.1 B
  obtain ⟨_,_,Z,_⟩ := Results.hasse_weil_smooth_proper.1 b ε r ll K _ _ _ W.variety
  exact Z.good.mono (fun v hv => (W.model v).mpr hv)

abbrev tateOn (P : PrimeAbove v) (T : Tate ℓ B) := T.ρ.comp (Inertia P).subtype

/-- Embed a field of good reduction into the fixed algebraic closure.
Both the prime and the finite field work for every auxiliary prime. -/
theorem potential_layer (good : PotentiallyGoodAt B v) :
    ∃ (P : PrimeAbove v) (E : Extension K), FiniteDimensional K E ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 K) ∉ v.asIdeal → ∀ T : Tate ℓ B,
        E.fixingSubgroup.comap (Inertia P).subtype ≤ (tateOn P T).ker := by
  obtain ⟨L,hL,hNum,hAlg,C,pr,w,hbc,hw,hred⟩ := good
  let _ : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure K) := i.toAlgebra
  let _ : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  let _ : IsAlgClosure L (AlgebraicClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  let c := IsAlgClosure.equiv L (AlgebraicClosure K) (AlgebraicClosure L)
  obtain ⟨Q,hQ,hQw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral w.asIdeal
    (S := 𝓞 (AlgebraicClosure K))
  have hQv : Q.LiesOver v.asIdeal := by
    rw [Ideal.liesOver_iff, ← Ideal.under_under (B := 𝓞 L), ← Ideal.over_def Q w.asIdeal]
    exact hw.over
  let P : PrimeAbove v := ⟨Q,hQ,hQv⟩
  let E := i.fieldRange
  have hE : FiniteDimensional K E :=
    Module.Finite.of_surjective i.equivFieldRange.toLinearMap i.equivFieldRange.surjective
  refine ⟨P, E, hE, ?_⟩
  intro ℓ hℓ ha T
  obtain ⟨U⟩ := full_tate_exists C ℓ
  have ha' : (ℓ : 𝓞 L) ∉ w.asIdeal := by
    rw [← map_natCast (algebraMap (𝓞 K) (𝓞 L)), ← Ideal.mem_of_liesOver w.asIdeal v.asIdeal]
    exact ha
  have hker := (good_iff_common c U ha' Q).mp hred
  intro g hg
  let s : Gal(AlgebraicClosure K/L) := {
    __ := g.val.toRingEquiv
    commutes' := fun a => (E.mem_fixingSubgroup_iff g.val).mp hg _ ⟨a, rfl⟩ }
  have hs : s ∈ Q.inertia Gal(AlgebraicClosure K/L) := by
    exact Ideal.mem_inertia.mpr (fun x => Ideal.mem_inertia.mp g.property x)
  exact (tate_kernel_tower hbc c T U s).mpr (hker s hs)

theorem finite_open_of_layer {P : PrimeAbove v} {E : Extension K}
    (T : Tate ℓ B) [FiniteDimensional K E]
    (h : E.fixingSubgroup.comap (Inertia P).subtype ≤ (tateOn P T).ker) :
    Finite (tateOn P T).range ∧ IsOpen ((tateOn P T).ker : Set (Inertia P)) := by
  have ho := IntermediateField.fixingSubgroup_isOpen E
  have hi : E.fixingSubgroup.FiniteIndex :=
    ⟨by rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  have hk := Subgroup.finiteIndex_of_le h
  exact ⟨Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange (tateOn P T)).surjective,
    Subgroup.isOpen_mono h (ho.preimage continuous_subtype_val)⟩

omit [NumberField K] in
private theorem auxiliary (v : Place K) : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 K) ∉ v.asIdeal := by
  by_cases h : (2 : 𝓞 K) ∈ v.asIdeal
  · refine ⟨3, Nat.prime_three, ?_⟩
    intro h3
    apply v.isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).2
    have h' : (3 : 𝓞 K) - 2 ∈ v.asIdeal := v.asIdeal.sub_mem h3 h
    norm_num at h'
    exact h'
  · exact ⟨2, Nat.prime_two, by simpa⟩

/-- Choose actual full Tate images. The group at each place is the
range of the representation on inertia. The bad set is exactly the
set of places without good reduction. -/
theorem tate_images_layer (B : AbelianVariety K) (good : ∀ v, PotentiallyGoodAt B v) :
    ∃ A : InertiaData.{0,0} K, Nonempty (TateImages B A) ∧
      (∀ v, IsOpen ((A.action v).ker : Set (Inertia (A.prime v)))) ∧
      (∀ v, v ∈ A.bad ↔ ¬ GoodReductionAt B v) ∧
      ∀ v, ∃ E : Extension K, FiniteDimensional K E ∧
        ∀ (l : ℕ) [Fact l.Prime], (l : 𝓞 K) ∉ v.asIdeal → ∀ T : Tate l B,
          E.fixingSubgroup.comap (Inertia (A.prime v)).subtype ≤ (tateOn (A.prime v) T).ker := by
  choose P E hE hker using fun v => potential_layer (good v)
  choose l hl ha using auxiliary (K := K)
  let _ : ∀ v, Fact (l v).Prime := fun v => ⟨hl v⟩
  let T (v : Place K) := Classical.choice (full_tate_exists B (l v))
  let R (v : Place K) := tateOn (P v) (T v)
  have hfin (v : Place K) : Finite (R v).range ∧ IsOpen ((R v).ker : Set (Inertia (P v))) :=
    finite_open_of_layer (T v) (hker v (l v) (ha v) (T v))
  have he (v : Place K) (g : Inertia (P v)) :
      (R v).rangeRestrict g = 1 ↔ (T v).ρ g.val = 1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hs : {v | ¬ GoodReductionAt B v}.Finite := good_cofinite B
  have hb (v : Place K) : v ∈ hs.toFinset ↔ ¬ GoodReductionAt B v :=
    hs.mem_toFinset
  have hbad (v : Place K) : v ∈ hs.toFinset ↔ ∃ g, (R v).rangeRestrict g ≠ 1 := by
    have hP := (P v).property.1
    have hov := (P v).property.2
    rw [hb, good_iff_tate (T v) (ha v) (P v).val]
    push Not
    constructor
    · rintro ⟨g,hg,hn⟩
      exact ⟨⟨g,hg⟩, fun h => hn ((he v _).mp h)⟩
    · rintro ⟨g,hn⟩
      exact ⟨g.val,g.property, fun h => hn ((he v _).mpr h)⟩
  let A : InertiaData.{0,0} K := {
    prime := P
    image := fun v => (R v).range
    finite := fun v => (hfin v).1
    action := fun v => (R v).rangeRestrict
    onto := fun v => (R v).rangeRestrict_surjective
    bad := hs.toFinset
    mem_bad := hbad }
  let H : TateImages B A := { ℓ := l, away := ha, T := T, action := he }
  refine ⟨A,⟨H⟩,?_,hb,fun v => ⟨E v,hE v,hker v⟩⟩
  intro v
  have hEq : ((R v).rangeRestrict).ker = (R v).ker := by
    ext g
    exact he v g
  change IsOpen (((R v).rangeRestrict).ker : Set (Inertia (P v)))
  rw [hEq]
  exact (hfin v).2

theorem tate_images (B : AbelianVariety K) (good : ∀ v, PotentiallyGoodAt B v) :
    ∃ A : InertiaData.{0,0} K, Nonempty (TateImages B A) ∧
      ∀ v, IsOpen ((A.action v).ker : Set (Inertia (A.prime v))) := by
  obtain ⟨A,H,ho,_⟩ := tate_images_layer B good
  exact ⟨A,H,ho⟩

end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.full_tate_exists
#print axioms NumberFieldES.GoodReduction.good_cofinite
#print axioms NumberFieldES.GoodReduction.potential_layer
#print axioms NumberFieldES.GoodReduction.finite_open_of_layer
#print axioms NumberFieldES.GoodReduction.tate_images