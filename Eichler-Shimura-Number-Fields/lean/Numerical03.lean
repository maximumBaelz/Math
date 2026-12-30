import Obstruction01

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Gal Qb IsFrob Zb)
open WeilDeligneTheory (Pt LocalInertiaGroup WeilDeligneRep₂ ptV)
open MainClauses.ArithmeticGeometry.AbelianModularity (motivic Belongs)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open MainClauses.AbelianCuspForms (Place Pair)
open AutomorphicTensorProduct (CF)
open scoped Classical

namespace NumberFieldES.Conductor

local instance : IsGalois ℚ Qb := IsGalois.mk

variable {x : Pt} {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {q p g : ℕ}


/-- A tame-inertia quotient and a determinant-one two-dimensional action
suffice if the prime and norm satisfy the numerical exclusions. -/
theorem inertia_numerical {Γ : Type} [Group Γ] [Finite Γ]
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℂ)
    (hi : Function.Injective ρ) (hd : ∀ y, (ρ y).det = 1)
    (htot : ∀ y : Γ, (orderOf y).totient ∣ 2 * g)
    (hp : p.Prime) (hnd : ¬ p - 1 ∣ 2 * g) (hex : NoInversion q g)
    (W : Subgroup Γ) [W.Normal] (hw : IsPGroup p W) [IsCyclic (Γ ⧸ W)]
    (φ : MulAut Γ) (B : Matrix (Fin 2) (Fin 2) ℂ) (hb : IsUnit B)
    (hφ : ∀ y, B * ρ y = ρ (φ y) * B)
    (htame : ∀ y, QuotientGroup.mk' W (φ y) = (QuotientGroup.mk' W y) ^ q) :
    IsCyclic Γ ∧ (∀ y, φ y = y) ∧ (∀ y, Commute B (ρ y)) ∧ Nat.card Γ ∣ q - 1 := by
  have hnp (y : Γ) := GoodReduction.prime_not_dvd_inertia hp (htot y) hnd
  have hinj : Function.Injective (QuotientGroup.mk' W) := by
    apply (injective_iff_map_eq_one _).mpr
    intro y hy
    have hmem : y ∈ W := by rw [← QuotientGroup.eq_one_iff]; exact hy
    obtain ⟨a, ha⟩ := hw ⟨y, hmem⟩
    have ht : y ^ p ^ a = 1 := congrArg W.subtype ha
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((hp.coprime_iff_not_dvd.mpr (hnp y)).pow_left a)
        (orderOf_dvd_of_pow_eq_one ht) (dvd_refl _))
  have hc : IsCyclic Γ := isCyclic_of_injective _ hinj
  have hact (y : Γ) : φ y = y ^ q := hinj ((htame y).trans (map_pow _ _ _).symm)
  have hfixed (y : Γ) : φ y = y := by
    have hm : Commute (φ y) y := by rw [hact]; exact (Commute.refl y).pow_left q
    rcases ESWild.eq_or_inv_of_commute_of_trace_eq ρ hi hd hm
      (ESFrobenius.trace_of_intertwining hb (hφ y)) with h|h
    · exact h
    have hdv : orderOf y ∣ q + 1 := by
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_succ, ← hact, h, inv_mul_cancel]
    have hle : orderOf y ≤ 2 := le_of_not_gt fun h' => hex _ h' hdv (htot y)
    have ht : orderOf y ∣ 2 := by
      have := orderOf_pos y
      rcases (show orderOf y = 1 ∨ orderOf y = 2 by omega) with h|h <;> simp [h]
    exact h.trans (inv_eq_of_mul_eq_one_right (by rw [← pow_two, ← orderOf_dvd_iff_pow_eq_one]; exact ht))
  refine ⟨hc, hfixed, fun y => (hφ y).trans (by rw [hfixed]), ?_⟩
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  rw [← hy]
  apply orderOf_dvd_of_pow_eq_one
  by_cases hq : 1 ≤ q
  · rw [pow_sub _ hq, pow_one, ← hact, hfixed, mul_inv_cancel]
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]

def HasWeilAction (x : Pt) (U : WeilDeligneRep₂ x.k x.P ℂ 2) (p : ℕ) : Prop :=
  ∀ (F : G) (hF : IsFrob x.k x.P F),
    let ρ := matInertia (x := x) U
    let j := U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)
    Finite ρ.range ∧ IsUnit j ∧ ∃ (φ : MulAut ρ.range) (W : Subgroup ρ.range) (_ : W.Normal),
      IsPGroup p W ∧ IsCyclic (ρ.range ⧸ W) ∧
      (∀ u, QuotientGroup.mk' W (φ u) = (QuotientGroup.mk' W u) ^ (Ideal.absNorm x.v.asIdeal)) ∧
      ∀ u : ρ.range, j * u.val.val = (φ u).val.val * j

theorem inertia_numerical_at (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (hp : p.Prime) (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (hex : NoInversion (Ideal.absNorm v.asIdeal) (Module.finrank ℚ P.E))
    (hact : HasWeilAction (ptV k v) U p) (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F) :
    IsCyclic (matInertia (x := ptV k v) U).range ∧
      (∀ z : (ptV k v).W, z.val ∈ J (ptV k v) →
        Commute (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)) (U.ρ z)) ∧
      Nat.card (matInertia (x := ptV k v) U).range ∣ Ideal.absNorm v.asIdeal - 1 := by
  let f := matInertia (x := ptV k v) U
  let ρ : f.range →* Matrix (Fin 2) (Fin 2) ℂ := (Units.coeHom _).comp f.range.subtype
  have hi : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hdet (y : f.range) : (ρ y).det = 1 := by
    obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective y
    exact hd _ w.property
  have htot (y : f.range) : (orderOf y).totient ∣ 2 * Module.finrank ℚ P.E := by
    rw [← orderOf_injective ρ hi]
    obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective y
    exact inertia_totient hP hrk U hr hd (Subgroup.inclusion (in_weil_group _) w) w.property
  obtain ⟨hf, hb, φ, W, hw, hW, hc, htame, hφ⟩ := hact F hF
  obtain ⟨hcyc, -, hcomm, hcard⟩ :=
    inertia_numerical ρ hi hdet htot hp hnd hex W hW φ _ hb hφ htame
  exact ⟨hcyc, fun z hz => hcomm (f.rangeRestrict ⟨z.val,hz⟩),hcard⟩



theorem closure_comm {G H : Type} [Group G] [Group H] (s : Set G)
    (u : (Subgroup.closure s) →* H)
    (hs : ∀ (x y : G) (hx : x ∈ s) (hy : y ∈ s),
      Commute (u ⟨x,Subgroup.subset_closure hx⟩) (u ⟨y,Subgroup.subset_closure hy⟩))
    (a b : Subgroup.closure s) : Commute (u a) (u b) := by
  refine Subgroup.closure_induction₂ (k := s)
    (p := fun h j hh hj => Commute (u ⟨h, hh⟩) (u ⟨j,hj⟩))
    hs ?_ ?_ ?_ ?_ ?_ ?_ a.property b.property
  · intro y hy
    change Commute (u 1) _
    rw [map_one]
    exact Commute.one_left _
  · intro y hy
    change Commute _ (u 1)
    rw [map_one]
    exact Commute.one_right _
  · intro y z w hy hz hw hyw hzw
    change Commute (u (⟨y,hy⟩ * ⟨z,hz⟩)) _
    rw [map_mul]
    exact hyw.mul_left hzw
  · intro y z w hy hz hw hwy hwz
    change Commute _ (u (⟨y,hy⟩ * ⟨z,hz⟩))
    rw [map_mul]
    exact hwy.mul_right hwz
  · intro y z hy hz h
    change Commute (u (⟨y,hy⟩ : Subgroup.closure s)⁻¹) _
    rw [map_inv]
    exact h.inv_left
  · intro y z hy hz h
    change Commute _ (u (⟨z,hz⟩ : Subgroup.closure s)⁻¹)
    rw [map_inv]
    exact h.inv_right

/-- Commuting with inertia for every Frobenius suffices. The quotient of
any two arithmetic Frobenius lifts belongs to inertia by the congruence
defining both lifts. The Weil group is generated by these lifts. -/
theorem comm_of_frob_central (x : Pt) (U : WeilDeligneRep₂ x.k x.P ℂ 2)
    (hc : ∀ (F : G) (hF : IsFrob x.k x.P F), ∀ z : x.W, z.val ∈ J x →
      Commute (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)) (U.ρ z)) :
    ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a := by
  let u := U.ρ.toHomUnits
  intro a b
  suffices hh : Commute (u a) (u b) from congrArg Units.val hh.eq
  refine closure_comm {F | IsFrob x.k x.P F} u ?_ a b
  · intro F H hF hH
    change IsFrob x.k x.P F at hF
    change IsFrob x.k x.P H at hH
    let f : x.W := ⟨F, Subgroup.subset_closure hF⟩
    let h : x.W := ⟨H, Subgroup.subset_closure hH⟩
    have hi : (h * f⁻¹).val ∈ J x := by
      change H * F⁻¹ ∈ J x
      refine ⟨Ideal.mem_inertia.mpr ?_, Subgroup.mul_mem _ hH.1 (Subgroup.inv_mem _ hF.1)⟩
      intro y
      have he := x.P.sub_mem (hH.2 (F⁻¹ • y)) (hF.2 (F⁻¹ • y))
      rw [sub_sub_sub_cancel_right, smul_inv_smul] at he
      rw [mul_smul]
      exact he
    have hi' : Commute (u f) (u (h * f⁻¹)) := Units.ext (hc F hF _ hi).eq
    have he := hi'.mul_right (Commute.refl (u f))
    rw [← map_mul, inv_mul_cancel_right] at he
    exact he

theorem numerical_comm_of_action (hP : Belongs P π) (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (hp : p.Prime) (hnd : ¬ p - 1 ∣ 2 * Module.finrank ℚ P.E)
    (hex : NoInversion (Ideal.absNorm v.asIdeal) (Module.finrank ℚ P.E))
    (hact : HasWeilAction (ptV k v) U p) :
    ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a :=
  comm_of_frob_central _ U fun F hF =>
    (inertia_numerical_at hP hrk U hr hd hp hnd hex hact F hF).2.1

#print axioms inertia_numerical
#print axioms comm_of_frob_central
#print axioms numerical_comm_of_action
end NumberFieldES.Conductor
end
