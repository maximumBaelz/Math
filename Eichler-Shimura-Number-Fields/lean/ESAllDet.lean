import ESParallelPairB
import ESDetLift

/-!
# The determinant at ramified and unramified places

The two labelled Hodge–Tate weights are 0 and 1. Apply the algebraic determinant
on the Galois and automorphic sides, then twist to weight zero. The Artin
comparison gives a single Galois representation of finite image at all places.
The final step compares its local values with the original determinant.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm

open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry (dual IsSemisimple IsIrreducible)
open MainClauses.ArithmeticGeometry.FunctorialOperations (IsAlgebraic)
open MainClauses.ArithmeticGeometry.Field (HasWeights)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open SectionsAndComplements.Close.FunctorialLifts
open NumberFieldES.Upstream (Linked)
open scoped Classical
namespace NumberFieldES.TateAction

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

namespace DetLift
private theorem iso_refl {n : ℕ} (φ : Fam k n) : φ.Iso φ :=
  ⟨fun _ => ⟨1,by simp,fun _ => by simp⟩,fun _ => ⟨Representation.Equiv.refl _⟩⟩

/-- Take the determinant and lower the Hodge–Tate weight by one. -/
theorem normalized {ρ : AdicRepresentation k ℓ 2} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (ll : IsLocalLanglandsData a ε r)
    (hc : Corresponds r ι ρ ψ)
    (hw : ∀ e, HasWeights ρ e ((0:ℤ) ::ₘ 1 ::ₘ 0)) :
    ∃ (χ χ' : Fam k 1) (τ' : AdicRepresentation k ℓ 1), IsLift delta ψ χ ∧ IsTwist 1 χ χ' ∧
      Corresponds r ι τ' χ' ∧ ∀ e, HasWeights τ' e ((0:ℤ) ::ₘ 0) := by
  have F := Results.functoriality_all_representations.2.2.1.1 a ε r ll k
  have G := F.2.2.2.2.1
  obtain ⟨τ,_,eq,_,ht⟩ := ((G ℓ 2 ι).2 ρ ψ hc).composite 1 delta algebraic
  obtain ⟨χ,hχ⟩ := (F.2.1 2 1 delta ψ algebraic hc.2.2.1).1
  have lift := (hχ χ).mpr (iso_refl χ)
  have hτ := (eq χ).mpr lift
  have T := (G ℓ 1 ι).2 τ χ hτ
  obtain ⟨⟨τ',ht'⟩,H⟩ := T.twist (-1)
  obtain ⟨χ',hχ'⟩ := (F.1.twist 1 χ .univ 1 hτ.2.2.1).1
  have twist := (hχ' χ').mpr (iso_refl χ')
  obtain ⟨eq',hw'⟩ := H τ' ht'
  refine ⟨χ,χ',τ',lift,twist,(eq' χ').mpr ?_,?_⟩
  · simpa using twist
  intro e
  have h := weights (ρ := ρ) (τ := τ) (e := e) (expHT.symm ▸ hw e) (T.weights e) (ht e)
  simpa using hw' e _ h

private theorem lift_aux {B F E : Type} [Field F] [Field B] [Field E] [Algebra E B]
    (i : F →+* E) (σ : B ≃ₐ[E] B) [IsAlgClosed B] :
    ∃ j : AlgebraicClosure F →+* B, (∀ x : F, j (algebraMap F _ x) = algebraMap E _ (i x)) ∧
    ∃ g : Gal(AlgebraicClosure F/F), ∀ y, j (g y) = σ (j y) := by
  let j₀ := (algebraMap E B).comp i
  let : Algebra F B := j₀.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] B := IsAlgClosed.lift
  refine ⟨j.toRingHom, fun x => j.commutes x, ?_⟩
  let : Algebra (AlgebraicClosure F) B := j.toRingHom.toAlgebra
  let : IsScalarTower F (AlgebraicClosure F) B :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  let f : AlgebraicClosure F →ₐ[F] B :=
    { σ.toRingEquiv.toRingHom.comp j.toRingHom with
      commutes' := by
        intro x
        change σ (j (algebraMap F _ x)) = j₀ x
        rw [j.commutes]
        exact σ.commutes (i x) }
  exact ⟨f.restrictNormal' (AlgebraicClosure F), fun y => f.restrictNormal_commutes _ y⟩

private theorem lift_weil (u : (lf v).W) :
    ∃ j : AlgebraicClosure k →+* (lf v).Kb,
    (∀ x : k, j (algebraMap k _ x) = algebraMap (lf v).K _ (algebraMap k _ x)) ∧
    ∃ g : Gal(AlgebraicClosure k/k), ∀ y, j (g y) = u.val.1 (j y) := by
  exact lift_aux (algebraMap k (lf v).K) u.val.1

/-- Finite image gives torsion on every local Weil group. -/
theorem artin_finite {χ : Fam k 1} {ι : PadicAlgCl ℓ ≃+* ℂ}
    {τ : AdicRepresentation k ℓ 1}
    (ll : IsLocalLanglandsData a ε r) (hc : Corresponds r ι τ χ)
    (hw : ∀ e, HasWeights τ e ((0:ℤ) ::ₘ 0))
    : ∃ m : ℕ, 0 < m ∧ ∀ (v : Place k) (u : (lf v).W), ((χ.fin v).ρ u).det ^ m = 1 := by
  have T := ((Results.artin_type_implies_artin.1.2 a ε r ll k).adic ℓ 1 ι).2
    τ χ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
  have hfin : (Set.range τ).Finite := (T.out 4 3).mp hw
  obtain ⟨R,hR,_,hχ⟩ := (T.out 4 2).mp hw
  let _ : Finite τ.range := hfin.to_subtype
  let m := Nat.card τ.range
  refine ⟨m,Nat.card_pos,?_⟩
  intro v u
  obtain ⟨j,hj,g,hg⟩ := lift_weil u
  obtain ⟨_,X,hX⟩ := hχ.1 v j hj
  have hd := congrArg Matrix.det (hX u g hg)
  rw [det_mul,det_mul] at hd
  have eq : ((χ.fin v).ρ u).det = (R g).val.det :=
    mul_right_cancel₀ (Units.ne_zero X.det) (hd.trans (mul_comm _ _))
  have h : τ.rangeRestrict g ^ m = 1 := pow_card_eq_one'
  have ht : τ g ^ m = 1 := congrArg Subtype.val h
  have hd' := congrArg (fun G : GL (Fin 1) (PadicAlgCl ℓ) => G.val.det) ht
  simp only [Units.val_pow_eq_pow_val,det_pow,GeneralLinearGroup.coe_one,det_one] at hd'
  rw [hR] at hd'
  change (ι.symm.toRingHom.mapMatrix (R g).val).det ^ m = 1 at hd'
  rw [← RingHom.map_det,← map_pow] at hd'
  rw [eq]
  exact ι.symm.injective (hd'.trans ι.symm.map_one.symm)
end DetLift

/-- For a parallel weight-two form the ratio of the determinant to the residue
cardinality has finite order. A single exponent works for all places, including ramified ones. -/
theorem det_rule_uniform (link : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hb : Belongs P π) :
    ∃ m : ℕ, 0 < m ∧ ∀ (v : Place k) (u : (lf v).W), deg u = -1 →
      ((ψ.fin v).ρ u).det ^ m = (Ideal.absNorm v.asIdeal : ℂ) ^ m := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := ((Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k).1.complex 2)
  obtain ⟨ρ,hρ,hwt⟩ := DetLift.parallel_pair link hp hb ι
  obtain ⟨χ,χ',τ',hl,ht,hχ',hw'⟩ := DetLift.normalized ll hρ hwt
  obtain ⟨m,hm,h⟩ := DetLift.artin_finite ll hχ' hw'
  refine ⟨m,hm,?_⟩
  intro v u hu
  have hd := h v u
  have hq : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    have hpos := NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact_mod_cast (show Ideal.absNorm v.asIdeal ≠ 0 by omega)
  rw [DetLift.norm_twist ht u hu,DetLift.fin hl,mul_pow,inv_pow,
      inv_mul_eq_one₀ (pow_ne_zero m hq)] at hd
  exact hd.symm

theorem det_rule_parallel (link : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hb : Belongs P π) (v : Place k) : DetRule ψ v := by
  obtain ⟨m,hm,h⟩ := det_rule_uniform link ll hp hb
  exact fun u hu => ⟨m,hm,h v u hu⟩
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.det_rule_parallel

