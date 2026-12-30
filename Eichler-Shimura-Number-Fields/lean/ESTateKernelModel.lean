import ESTateImages

/-!
# The exact local Tate kernel and a field realizing it

Every open subgroup of a subgroup of the absolute Galois group is the
intersection with an open subgroup of the ambient group. At an inertia
group, this realizes the kernel of the Tate action by the inertia of a
finite field extension. The resulting good reduction model gives
independence of the kernel from the auxiliary prime.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix CategoryTheory
open MainClauses.AbelianCuspForms (AbelianVariety AbelianScheme ringAt Tate IsBaseChange)
open MainClauses.ArithmeticGeometry.AbelGeometry (PotentiallyGoodAt)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open scoped Classical Pointwise
namespace NumberFieldES.GoodReduction
variable {K : Type} [Field K] [NumberField K] {v : Place K}
  {B : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]

theorem realize_open (I : Subgroup (AbsGal K)) (U : Subgroup I) (ho : IsOpen (U : Set I)) :
    ∃ L : Extension K, FiniteDimensional K L ∧ L.fixingSubgroup.comap I.subtype = U := by
  obtain ⟨S,hS,hs⟩ := isOpen_induced_iff.mp ho
  have hs1 : (1 : AbsGal K) ∈ S := by
    change (1 : I) ∈ Subtype.val ⁻¹' S
    rw [hs]
    exact U.one_mem
  obtain ⟨N,hN⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois S).mp
    (hS.mem_nhds hs1)
  have hni : N.fixingSubgroup.comap I.subtype ≤ U := by
    intro g hg
    change g ∈ (U : Set I)
    rw [← hs]
    exact hN hg
  let J := U.map I.subtype ⊔ N.fixingSubgroup
  have hj : IsOpen (J : Set (AbsGal K)) := Subgroup.isOpen_mono le_sup_right
    (IntermediateField.fixingSubgroup_isOpen N.toIntermediateField)
  let H : ClosedSubgroup (AbsGal K) := ⟨J,J.isClosed_of_isOpen hj⟩
  let L : Extension K := IntermediateField.fixedField H.toSubgroup
  have hl : L.fixingSubgroup = J := InfiniteGalois.fixingSubgroup_fixedField H
  refine ⟨L,(InfiniteGalois.isOpen_iff_finite L).mp (by rw [hl]; exact hj),?_⟩
  rw [hl]
  apply le_antisymm
  · intro g hg
    obtain ⟨_,⟨i,hi,rfl⟩,n,hn,he⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show g.val ∈ J from hg)
    have h : i⁻¹ * g ∈ N.fixingSubgroup.comap I.subtype := by
      change i.val⁻¹ * g.val ∈ N.fixingSubgroup
      change i.val * n = g.val at he
      rw [← he,inv_mul_cancel_left]
      exact hn
    simpa using U.mul_mem hi (hni h)
  · intro i hi
    exact (show U.map I.subtype ≤ J from le_sup_left) ⟨i,hi,rfl⟩

theorem place_below (P : PrimeAbove v) (L : Extension K) [FiniteDimensional K L]
    [NumberField L] : ∃ w : Place L, P.val.LiesOver w.asIdeal ∧ w.asIdeal.LiesOver v.asIdeal := by
  have := P.property.1
  have := P.property.2
  have h : (P.val.under (𝓞 L)).under (𝓞 K) = v.asIdeal := by
    rw [Ideal.under_under, ← Ideal.over_def P.val v.asIdeal]
  have hn : P.val.under (𝓞 L) ≠ ⊥ := by
    intro hz
    rw [hz,Ideal.under_bot] at h
    exact v.ne_bot h.symm
  exact ⟨⟨P.val.under (𝓞 L),inferInstance,hn⟩,⟨rfl⟩,⟨h.symm⟩⟩

omit [NumberField K] in
theorem good_iff_layer (P : PrimeAbove v) (T : Tate ℓ B)
    (ha : (ℓ : 𝓞 K) ∉ v.asIdeal) {L : Extension K} [FiniteDimensional K L]
    [NumberField L] {w : Place L} (hw : P.val.LiesOver w.asIdeal)
    (hov : w.asIdeal.LiesOver v.asIdeal)
    {C : AbelianVariety L} {pr : C.X.left ⟶ B.X.left}
    (bc : IsBaseChange (algebraMap K L) B.X C.X pr) :
    GoodReductionAt C w ↔
      L.fixingSubgroup.comap (Inertia P).subtype ≤ (tateOn P T).ker := by
  have := P.property.1
  have ha' : (ℓ : 𝓞 L) ∉ w.asIdeal := by
    rw [← map_natCast (algebraMap (𝓞 K) (𝓞 L)), ← Ideal.mem_of_liesOver w.asIdeal v.asIdeal]
    exact ha
  obtain ⟨c⟩ := Frobenius.closure_choice K L
  obtain ⟨U⟩ := full_tate_exists C ℓ
  rw [good_iff_common c U ha' P.val]
  constructor
  · intro h g hg
    let u : L.fixingSubgroup := ⟨g.val,hg⟩
    exact (base_change_tate bc c T U u).mpr
      (h _ ((InertiaData.intermediate_inertia L P.val u).mpr g.property))
  · intro h g hg
    obtain ⟨u,rfl⟩ := L.fixingSubgroupEquiv.surjective g
    have hi := (InertiaData.intermediate_inertia L P.val u).mp hg
    exact (base_change_tate bc c T U u).mp (h (show (⟨u.val,hi⟩ : Inertia P) ∈
      L.fixingSubgroup.comap (Inertia P).subtype from u.property))

theorem kernel_le_of_open (P : PrimeAbove v) (T : Tate ℓ B)
    (ha : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (ho : IsOpen ((tateOn P T).ker : Set (Inertia P))) {q : ℕ} [Fact q.Prime]
    (U : Tate q B) (hb : (q : 𝓞 K) ∉ v.asIdeal) :
    (tateOn P T).ker ≤ (tateOn P U).ker := by
  obtain ⟨L,hL,he⟩ := realize_open _ _ ho
  let _ := NumberField.of_module_finite K L
  obtain ⟨w,hw,hov⟩ := place_below P L
  obtain ⟨C,pr,bc⟩ := exists_base_change B L
  rw [← he, ← good_iff_layer P U hb hw hov bc, good_iff_layer P T ha hw hov bc, he]

/-- The field can be chosen with exactly the given inertia kernel.
The two displayed base changes exhibit the generic fibre of an actual
abelian scheme over the valuation ring at the chosen place. -/
theorem model_of_images {A : InertiaData.{0,0} K} (H : TateImages B A)
    (v : Place K) (ho : IsOpen ((A.action v).ker : Set (Inertia (A.prime v)))) :
    ∃ (L : Extension K) (_ : FiniteDimensional K L) (_ : NumberField L)
      (w : Place L) (C : AbelianVariety L) (pr : C.X.left ⟶ B.X.left)
      (M : AbelianScheme (ringAt w)) (u : C.X.left ⟶ M.X.left),
      L.fixingSubgroup.comap (Inertia (A.prime v)).subtype = (A.action v).ker ∧
      (A.prime v).val.LiesOver w.asIdeal ∧ w.asIdeal.LiesOver v.asIdeal ∧
      IsBaseChange (algebraMap K L) B.X C.X pr ∧ IsBaseChange (ringAt w).subtype M.X C.X u := by
  obtain ⟨L,hL,he⟩ := realize_open _ _ ho
  let hl := NumberField.of_module_finite K L
  obtain ⟨w,hw,hov⟩ := place_below (A.prime v) L
  obtain ⟨C,pr,bc⟩ := exists_base_change B L
  obtain ⟨M,u,hu⟩ := (good_iff_layer (A.prime v) (H.T v) (H.away v) hw hov bc).mpr
    (by rw [he]; exact fun g hg => (H.action v g).mp hg)
  exact ⟨L,hL,hl,w,C,pr,M,u,he,hw,hov,bc,hu⟩

/-- The chosen action detects the kernel for *every* full Tate module
at every auxiliary prime, with no requirement that choices coincide. -/
theorem tate_images_full (B : AbelianVariety K) (good : ∀ v, PotentiallyGoodAt B v) :
    ∃ A : InertiaData.{0,0} K, Nonempty (TateImages B A) ∧
      (∀ v, IsOpen ((A.action v).ker : Set (Inertia (A.prime v)))) ∧
      (∀ v, v ∈ A.bad ↔ ¬ GoodReductionAt B v) ∧
      ∀ (v : Place K) (l : ℕ) [Fact l.Prime], (l : 𝓞 K) ∉ v.asIdeal →
        ∀ (T : Tate l B) (g : Inertia (A.prime v)), A.action v g = 1 ↔ T.ρ g.val = 1 := by
  obtain ⟨A,⟨H⟩,ho,hbad,hE⟩ := tate_images_layer B good
  refine ⟨A,⟨H⟩,ho,hbad,?_⟩
  intro v l hl ha T g
  obtain ⟨E,hL,h⟩ := hE v
  have hT := (finite_open_of_layer T (h l ha T)).2
  have hU := (finite_open_of_layer (H.T v) (h (H.ℓ v) (H.away v) (H.T v))).2
  rw [H.action]
  change g ∈ (tateOn (A.prime v) (H.T v)).ker ↔ g ∈ (tateOn (A.prime v) T).ker
  exact ⟨fun hg => kernel_le_of_open _ _ (H.away v) hU T ha hg,
    fun hg => kernel_le_of_open _ _ ha hT (H.T v) (H.away v) hg⟩

end NumberFieldES.GoodReduction
