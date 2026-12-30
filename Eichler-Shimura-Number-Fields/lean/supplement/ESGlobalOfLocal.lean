import ESGlobalCyclic

/-! The global deduction of Corollary 5 from the local conclusions.
Use a single Tate realization at each bad place, independently of the
auxiliary prime chosen by the global construction. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Module Matrix
open MainClauses.AbelianCuspForms (AbelianVariety Tate)
open MainClauses.ArithmeticGeometry.AbelGeometry (PotentiallyGoodAt)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open scoped Classical Pointwise
namespace NumberFieldES.GoodReduction
variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}

def LocalTateConclusion (B : AbelianVariety K) (g : ℕ) : Prop :=
  ∀ (v : Place K), ¬ GoodReductionAt B v → ∀ P : PrimeAbove v,
    ∃ (l : ℕ) (_ : Fact l.Prime) (T : Tate l B),
      (l : 𝓞 K) ∉ v.asIdeal ∧ IsCyclic (tateOn P T).range ∧
      (Nat.card (tateOn P T).range).totient ∣ 2 * g ∧
      ∀ a b : Decomp P, Commute (T.ρ a.val) (T.ρ b.val)

private theorem identify_image {G U V : Type} [Group G] [Group U] [Group V]
    (f : G →* U) (onto : Function.Surjective f) (r : G →* V)
    (hk : ∀ x, f x = 1 ↔ r x = 1) : Nonempty (U ≃* r.range) := by
  have e : f.ker = r.ker := by ext x; exact hk x
  let q := QuotientGroup.quotientKerEquivOfSurjective f onto
  exact ⟨q.symm.trans <| (QuotientGroup.quotientMulEquivOfEq e).trans <|
    QuotientGroup.quotientKerEquivRange r⟩

theorem global_of_local_tate (B : AbelianVariety K) {g : ℕ}
    (good : ∀ v, PotentiallyGoodAt B v) (loc : LocalTateConclusion B g) :
    ∃ A : InertiaData.{0,0} K, Nonempty (TateImages B A) ∧
      (∀ v, v ∈ A.bad ↔ ¬ GoodReductionAt B v) ∧
      A.LocalInput ∧ CyclicDegrees B A ∧
      (∀ v ∈ A.bad, (A.order v).totient ∣ 2 * g) ∧
      (g = 1 → A.M₀ ∣ 12 ∧ IsLeast (GoodDegrees (GoodOver B)) A.M₀ ∧
        ∃ L : Extension K, CyclicField L ∧ GoodOver B L ∧ finrank K L = A.M₀) := by
  obtain ⟨A,⟨H⟩,ho,hbad,common⟩ := tate_images_full B good
  have step (v : Place K) (hv : v ∈ A.bad) :
      (IsCyclic (A.image v) ∧ ExtendsInertia (A.prime v) (A.action v)) ∧
      (A.order v).totient ∣ 2 * g := by
    obtain ⟨l,fl,T,away,cy,degree,comm⟩ := loc v ((hbad v).mp hv) (A.prime v)
    have hk := common v l away T
    obtain ⟨e⟩ := identify_image (A.action v) (A.onto v) (tateOn (A.prime v) T) hk
    obtain ⟨J,hJ⟩ := lift_at_prime (A.prime v)
    let i := inertiaInclusion (A.prime v)
    have : IsCyclic (tateOn (A.prime v) T).range := cy
    refine ⟨⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩, ?_⟩
    · exact extension_on_block J hJ (A.action v) (ho v) T.ρ hk
        (fun a b => comm (i a) (i b)) (fun b => comm J (i b))
    · rw [InertiaData.order, Nat.card_congr e.toEquiv]
      exact degree
  have inp : A.LocalInput := fun v hv => (step v hv).1
  have degrees : CyclicDegrees B A :=
    A.corollary5 (Wang.extension K) inp (geometric_criterion B A H (all_base_changes B))
  refine ⟨A,⟨H⟩,hbad,inp,degrees,fun v hv => (step v hv).2,?_⟩
  intro hg
  subst g
  have dv : A.M₀ ∣ 12 := by
    apply Finset.lcm_dvd
    intro v hv
    apply rational_order_dvd_twelve
    simpa using (step v hv).2
  have h8 : ¬ 8 ∣ A.M₀ := fun h => (by decide : ¬ 8 ∣ 12) (h.trans dv)
  exact ⟨dv,degrees.2.2 h8⟩

end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.global_of_local_tate
