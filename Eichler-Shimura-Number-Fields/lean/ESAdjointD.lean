import ESNonsplitAllB
import ESNumberFields


set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
namespace NumberFieldES.Projective
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

theorem scalar_integral (A : Mat) (hu : A.det ≠ 0) {m : ℕ} (hm : m ≠ 0)
    {c : ℂ} (he : A^m = c • (1 : Mat)) : IsIntegral ℤ (A.trace^2 / A.det) := by
  obtain ⟨z₀,hval⟩ := Module.End.exists_eigenvalue (Algebra.lmul ℂ Mat A)
  obtain ⟨Z,hZ⟩ := hval.exists_hasEigenvector
  have hp (i : ℕ) : A^i * Z = z₀^i • Z := by
    change Algebra.lmul ℂ Mat (A^i) Z = _
    rw [map_pow]
    exact hZ.pow_apply i
  have h1 : A * Z = z₀ • Z := hZ.apply_eq_smul
  have hem : z₀^m = c := by
    apply smul_left_injective ℂ hZ.2
    dsimp only
    rw [← hp,he,Matrix.smul_mul,one_mul]
  have hd : A.det^m = c^2 := by
    rw [← det_pow,he,det_smul,det_one,mul_one,Fintype.card_fin]
  have he0 : z₀ ≠ 0 := by
    intro h
    rw [h, zero_pow hm] at hem
    exact pow_ne_zero m hu (by rw [hd,←hem]; norm_num)
  have heq : A^2 + A.det • (1 : Mat) = A.trace • A := by
    rw [pow_two,det_fin_two,trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two] <;> ring
  have ht : z₀^2 + A.det = A.trace * z₀ := by
    apply smul_left_injective ℂ hZ.2
    dsimp only
    have he' := congrArg (fun X : Mat => X * Z) heq

    rw [add_mul,hp,Matrix.smul_mul,one_mul,Matrix.smul_mul,h1] at he'
    rw [add_smul,he',mul_smul]
  let z : ℂ := z₀^2/A.det
  have hz : z^m = 1 := by
    unfold z
    rw [div_pow,←pow_mul,Nat.mul_comm,pow_mul,hem,←hd,div_self (pow_ne_zero m hu)]
  have hi : IsIntegral ℤ z := IsIntegral.of_pow (Nat.pos_of_ne_zero hm) (by rw [hz]; exact isIntegral_one)
  have hj : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow (Nat.pos_of_ne_zero hm) (by rw [inv_pow,hz,inv_one]; exact isIntegral_one)
  have hr : A.trace^2/A.det = z + z⁻¹ + 2 := by
    rw [show A.trace = (z₀^2+A.det)/z₀ from (div_eq_iff he0).mpr ht |>.symm]
    unfold z
    field_simp
    ring
  rw [hr]
  rw [← one_add_one_eq_two]
  exact (hi.add hj).add (isIntegral_one.add isIntegral_one)

theorem comm_iff (A B : Mat) (h : A*B = B*A) :
    (A 0 0-A 1 1) * B 0 1 = (B 0 0-B 1 1) * A 0 1 ∧
    (A 0 0-A 1 1) * B 1 0 = (B 0 0-B 1 1) * A 1 0 ∧
    A 0 1 * B 1 0 = B 0 1 * A 1 0 := by
  have H (i j : Fin 2) := congrFun (congrFun h i) j
  simp only [mul_apply,Fin.sum_univ_two] at H
  exact ⟨by linear_combination H 0 1,by linear_combination -H 1 0,
    by linear_combination H 0 0⟩

theorem central (A B C : Mat) (ha : ¬∃ c : ℂ, A = c • (1 : Mat))
    (hb : A*B = B*A) (hc : A*C = C*A) : B*C = C*B := by
  obtain ⟨b₁,b₂,b₃⟩ := comm_iff A B hb
  obtain ⟨c₁,c₂,c₃⟩ := comm_iff A C hc
  have hn : A 0 0 ≠ A 1 1 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 := by
    by_contra! h
    apply ha
    refine ⟨A 1 1,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h.1,h.2.1,h.2.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mul_apply,Fin.sum_univ_two] <;> grind

end NumberFieldES.Projective
#print axioms NumberFieldES.Projective.scalar_integral
#print axioms NumberFieldES.Projective.central
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Qb Zb IsFrob)
open WeilDeligneTheory (ptV Pt WeilDeligneRep₂ LocalInertiaGroup)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open NumberFieldES.Conductor (J)
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction
open Ramification
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {ℓ : ℕ} [Fact ℓ.Prime]


open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open AutomorphicRepresentation (Fam)
open Upstream

variable {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}



open ESFrobenius Conductor
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm


open MainClauses.ArithmeticGeometry.Place


theorem comm_nonintegral {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (hI : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F)
    (ht : let A := U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹;
          ¬ IsIntegral ℤ (A.trace^2/A.det)) :
    ∀ u z, U.ρ u * U.ρ z = U.ρ z * U.ρ u := by
  obtain ⟨p,_,_,_,hp,hv,_⟩ := weil_data (ptV k v) U
  obtain ⟨hfin,hunit,φ,_,_,_,_,_,he⟩ := weil_action (ptV k v) hp hv F hF U
  let ρ := weilInertia (ptV k v) U
  let R := (Units.coeHom _).comp ρ.range.subtype
  let w : (ptV k v).W := ⟨F, Subgroup.subset_closure hF⟩
  let B := U.ρ w
  let A := U.ρ w⁻¹
  let m := orderOf φ
  have hb (n : ℕ) (u : ρ.range) : B^n * R u = R ((φ^n) u) * B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ←Matrix.mul_assoc,
          show B * R ((φ^n) u) = R (φ ((φ^n) u)) * B from he _, Matrix.mul_assoc, pow_succ']
        try rfl
  have hb' (u : ρ.range) : B^m * R u = R u * B^m := by
    rw [hb,show φ^m = 1 from pow_orderOf_eq_one φ]
    try rfl
  have hBA : B * A = 1 := by unfold A B; rw [←map_mul,mul_inv_cancel,map_one]
  have hAB : A * B = 1 := by unfold A B; rw [←map_mul,inv_mul_cancel,map_one]
  have hBA' : B^m * A^m = 1 := by
    rw [← (show Commute B A from hBA.trans hAB.symm).mul_pow, hBA, one_pow]
  have ha (u : ρ.range) : A^m * R u = R u * A^m := by
    apply (hunit.pow m).mul_left_cancel
    change B^m * _ = B^m * _
    rw [←Matrix.mul_assoc,hBA',one_mul,←Matrix.mul_assoc,hb',Matrix.mul_assoc,hBA',mul_one]
  have hns : ¬∃ c : ℂ, A^m = c • (1 : Projective.Mat) := by
    rintro ⟨c,hc⟩
    have hu : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A |>.mp ((Group.isUnit w⁻¹).map U.ρ)).ne_zero
    exact ht (Projective.scalar_integral A hu (orderOf_pos φ).ne' hc)
  have hin : Function.Injective R := fun _ _ h => Subtype.ext (Units.ext h)
  have hd (u : ρ.range) : (R u).det = 1 := by
    obtain ⟨z, rfl⟩ := ρ.rangeRestrict_surjective u
    exact hI (Subgroup.inclusion (in_weil_group (ptV k v)) z) z.property
  refine weil_commute (ptV k v) F hF U ?_ ?_
  · apply ESWild.cyclic_of_commuting R hin hd
    intro u z
    apply hin
    rw [map_mul,map_mul]
    exact Projective.central _ _ _ hns (ha u) (ha z)
  · intro u
    have hpow : A^m * B = B * A^m := (Commute.pow_left (show Commute A B from hAB.trans hBA.symm) m).eq
    exact Projective.central _ _ _ hns hpow (ha u)

theorem by_adjoint_trace {I : Ideal (𝓞 k)} (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π) {p : ℕ} [Fact p.Prime]
    (ram : RamifiedAt P D p)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hU : IsRec (motivic π) v U)
    (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F)
    (ht : ¬IsIntegral ℤ ((U.ρ (⟨F,Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace^2 /
          (Ideal.absNorm v.asIdeal : ℂ))) :
    PrincipalAt P r ψ v ∧ Even (orderAt I v) := by
  have hb := h.matched.1
  have good := potential_everywhere hp hb h.matched.2.2.2.2.1 M ram v
  obtain ⟨hI,hF'⟩ := parameter_determinants hp hw hb hU
  have hc := comm_nonintegral (U := U) hI F hF (by
    dsimp only; rw [hF' F hF]; exact ht)
  refine ⟨link.principal_of_motivic ll hb good U hU hc, ?_⟩
  have hz := (link.good_iff_motivic ll hb U hU).mp good
  obtain ⟨V,hV,hn,hc',hd⟩ := Untwist.motivic_to_unitary U hU hz
    (fun u z _ _ => hc u z) hI
  exact form_even_inertia hp V hV (h.exactIdeal.2 v) hn hc' hd


/-- In the remaining case every nonsplit coefficient prime lies over p,
and every normalized square trace of every geometric Frobenius is integral. -/
def IntegralFrobenius (π : CF k) (v : Place k) : Prop :=
  ∀ (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2), IsRec (motivic π) v U →
    ∀ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
      IsIntegral ℤ ((U.ρ (⟨F,Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace^2 /
          (Ideal.absNorm v.asIdeal : ℂ))

theorem finite_remaining [NumberField P.E] {d : ℕ} {I : Ideal (𝓞 k)}
    (hp : ParallelTwo π) (h : ArithmeticData π P d I) (M : Lie.RationalModel P D)
    (ns : d = 2 → FiniteRamification P D)
    (test : Trivial π → d = 2 → ∀ v : Place k, v.asIdeal ∣ I →
      (∀ (p : ℕ) [Fact p.Prime], RamifiedAt P D p → (p : 𝓞 k) ∈ v.asIdeal) →
      IntegralFrobenius π v → ImageEvidence π P D v) :
    LocalData π P d I ∧ BadData π P d I := by
  obtain ⟨a,ε,r,ll,ψ,link⟩ := linked_from_gln hp h.matched.1
  apply from_bad_places hp h ll link
  intro h2 v hv
  subst d
  obtain ⟨p,fp,ram⟩ := ns rfl
  have hg := potential_everywhere hp h.matched.1 h.matched.2.2.2.2.1 M ram v
  refine ⟨hg, fun hw => ?_⟩
  by_cases ha : NonsplitAway P D v
  · exact by_nonsplit_away hp h M ll link hw ha
  have hs (ℓ : ℕ) [hl : Fact ℓ.Prime] (ram' : RamifiedAt P D ℓ) :
      (ℓ : 𝓞 k) ∈ v.asIdeal :=
    Classical.byContradiction fun hne => ha ⟨ℓ,hl,hne,ram'⟩
  by_cases hi : IntegralFrobenius π v
  · exact (test hw rfl v hv hs hi).conclusion hp h M ll link hw hv hg
  unfold IntegralFrobenius at hi
  push Not at hi
  obtain ⟨U,hU,F,hF,ht⟩ := hi
  exact by_adjoint_trace hp h M ll link hw ram U hU F hF ht

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.by_adjoint_trace
#print axioms NumberFieldES.TateAction.finite_remaining

