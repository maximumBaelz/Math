import GWFinal
import ESTateImages

/-!
# Cyclic extensions with good reduction over a prescribed set of places

Keep each chosen inertia action on the set and replace it by the trivial
action elsewhere. Its image is a subgroup of the original image. The new
inertia criterion tests every prime above every place of the set.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory NumberField Matrix Module
open MainClauses.AbelianCuspForms (AbelianVariety IsBaseChange Tate)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open scoped Classical Pointwise

namespace NumberFieldES.GoodReduction

variable {K : Type} [Field K] [NumberField K]

namespace InertiaData
variable (A : InertiaData.{0,0} K) (T : Set (Place K))

def MOn : ℕ := (A.bad.filter (· ∈ T)).lcm A.order

def selected (v : Place K) : Inertia (A.prime v) →* A.image v :=
  if v ∈ T then A.action v else 1

theorem selected_one (v : Place K) (g : Inertia (A.prime v)) :
    (A.selected T v).rangeRestrict g = 1 ↔ (v ∈ T → A.action v g = 1) := by
  have he : (A.selected T v).rangeRestrict g = 1 ↔ A.selected T v g = 1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [he]
  by_cases hv : v ∈ T <;> simp [selected,hv]

def cut : InertiaData.{0,0} K where
  prime := A.prime
  image := fun v => (A.selected T v).range
  action := fun v => (A.selected T v).rangeRestrict
  onto := fun v => (A.selected T v).rangeRestrict_surjective
  bad := A.bad.filter (· ∈ T)
  mem_bad := by
    intro v
    rw [Finset.mem_filter, A.mem_bad]
    simp_rw [ne_eq,selected_one]
    by_cases hv : v ∈ T <;> simp [hv]

theorem cut_action (v : Place K) (g : Inertia (A.prime v)) :
    (A.cut T).action v g = 1 ↔ (v ∈ T → A.action v g = 1) :=
  A.selected_one T v g

theorem cut_order {v : Place K} (hv : v ∈ T) : (A.cut T).order v = A.order v := by
  have h : Function.Surjective (A.selected T v) := by
    rw [selected, ite_eq_left hv]
    exact A.onto v
  let e : (A.selected T v).range ≃ A.image v :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun y => ⟨⟨y,h y⟩,rfl⟩⟩
  exact Nat.card_congr e

theorem cut_degree : (A.cut T).M₀ = A.MOn T := by
  exact Finset.lcm_congr (s₂ := A.bad.filter (· ∈ T)) rfl
    (fun _ hv => A.cut_order T (Finset.mem_filter.mp hv).2)

theorem cut_local
    (hloc : ∀ v ∈ A.bad, v ∈ T → IsCyclic (A.image v) ∧ ExtendsInertia (A.prime v) (A.action v)) :
    (A.cut T).LocalInput := by
  intro v hv
  obtain ⟨hb,ht⟩ := Finset.mem_filter.mp (show v ∈ A.bad.filter (· ∈ T) from hv)
  obtain ⟨hcyc,r,ho,hr⟩ := hloc v hb ht
  have h : Function.Surjective (A.selected T v) := by
    rw [selected, ite_eq_left ht]
    exact A.onto v
  let s := r.codRestrict (A.selected T v).range (fun x => h (r x))
  have he : s.ker = r.ker := by
    ext x
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  refine ⟨?_,s,by rw [he]; exact ho,?_⟩
  · change IsCyclic (A.selected T v).range
    infer_instance
  · intro g
    apply Subtype.ext
    change r (inertiaInclusion (A.prime v) g) = A.selected T v g
    rw [hr,selected,ite_eq_left ht]

end InertiaData

variable (B : AbelianVariety K) (A : InertiaData.{0,0} K) (T : Set (Place K))

/-- Every place above one of the specified places is required to be good. -/
def GoodOn (L : Extension K) : Prop :=
  ∃ (_ : NumberField L) (C : AbelianVariety L) (pr : C.X.left ⟶ B.X.left),
    IsBaseChange (algebraMap K L) B.X C.X pr ∧
      ∀ w : Place L, w.under (𝓞 K) ∈ T → GoodReductionAt C w

theorem good_on_iff (H : TateImages B A)
    {L : Extension K} [FiniteDimensional K L] [NumberField L] {C : AbelianVariety L}
    {pr : C.X.left ⟶ B.X.left} (bc : IsBaseChange (algebraMap K L) B.X C.X pr) :
    (∀ w : Place L, w.under (𝓞 K) ∈ T → GoodReductionAt C w) ↔
      (A.cut T).UnramifiedAfter L := by
  obtain ⟨c⟩ := Frobenius.closure_choice K L
  let R (v : Place K) : AbsGal K →* GL (Fin (H.T v).N) ℚ_[H.ℓ v] :=
    if v ∈ T then (H.T v).ρ else 1
  have hR (v) (g : Inertia ((A.cut T).prime v)) :
      (A.cut T).action v g = 1 ↔ R v g.val = 1 := by
    rw [A.cut_action]
    by_cases hv : v ∈ T
    · simp only [R,ite_eq_left hv,hv,true_implies]
      exact H.action v g
    · simp [R,hv]
  rw [(A.cut T).unramified_iff_all_primes L R hR]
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
    obtain ⟨U⟩ := full_tate_exists C (H.ℓ v)
    rw [good_iff_common c U haway Q]
    constructor
    · intro h u hu
      exact (base_change_tate bc c (H.T v) U u).mpr (h _ hu)
    · intro h g hg
      obtain ⟨u, rfl⟩ := L.fixingSubgroupEquiv.surjective g
      exact (base_change_tate bc c (H.T v) U u).mp (h _ hg)
  constructor
  · intro h v Q hQ hov
    by_cases hv : v ∈ T
    · have hn : Q.under (𝓞 L) ≠ ⊥ := by
        intro hz
        rw [← Ideal.under_under (B := 𝓞 L), hz, Ideal.under_bot] at hov
        exact v.ne_bot hov.symm
      let w : Place L := ⟨Q.under (𝓞 L),inferInstance,hn⟩
      have hq : Q.LiesOver w.asIdeal := ⟨rfl⟩
      have hw : w.under (𝓞 K) = v := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        exact (Ideal.under_under Q).trans hov
      simpa only [R,ite_eq_left hv] using (step v w Q hov).mp (h w (hw.symm ▸ hv))
    · simp [R,hv]
  · intro h w hw
    obtain ⟨Q,hQ,hv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral w.asIdeal
      (S := 𝓞 (AlgebraicClosure K))
    let v := w.under (𝓞 K)
    have hov : Q.under (𝓞 K) = v.asIdeal := by
      rw [← Ideal.under_under (B := 𝓞 L), ← Ideal.over_def Q w.asIdeal]
      rfl
    apply (step v w Q hov).mpr
    have ht : v ∈ T := hw
    simpa only [R,ite_eq_left ht] using h v Q hQ hov

theorem selected_criterion (H : TateImages B A) :
    (A.cut T).ReductionCriterion (GoodOn B T) := by
  intro L hL
  constructor
  · rintro ⟨hF,C,pr,bc,hg⟩
    exact (good_on_iff B A T H bc).mp hg
  · intro hu
    let hF := NumberField.of_module_finite K L
    obtain ⟨C,pr,bc⟩ := all_base_changes B L hL
    exact ⟨hF,C,pr,bc,(good_on_iff B A T H bc).mpr hu⟩

/-- The degree lower bound holds even for competing non-Galois fields.
The only possible excess in the cyclic realization is the Wang factor. -/
theorem cyclic_on (H : TateImages B A)
    (hloc : ∀ v ∈ A.bad, v ∈ T → IsCyclic (A.image v) ∧ ExtendsInertia (A.prime v) (A.action v)) :
    (∀ n ∈ GoodDegrees (GoodOn B T), A.MOn T ∣ n) ∧
    (∃ L : Extension K, CyclicField L ∧ GoodOn B T L ∧
      (finrank K L = A.MOn T ∨ (8 ∣ A.MOn T ∧ finrank K L = 2 * A.MOn T))) ∧
    (¬ 8 ∣ A.MOn T → IsLeast (GoodDegrees (GoodOn B T)) (A.MOn T) ∧
      ∃ L : Extension K, CyclicField L ∧ GoodOn B T L ∧ finrank K L = A.MOn T) := by
  rw [← A.cut_degree T]
  exact (A.cut T).corollary5 (Wang.extension K) (A.cut_local T hloc)
    (selected_criterion B A T H)

end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.InertiaData.cut_local
#print axioms NumberFieldES.GoodReduction.cyclic_on
