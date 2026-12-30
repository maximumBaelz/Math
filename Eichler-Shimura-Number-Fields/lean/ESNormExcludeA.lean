import ESNormObstructA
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

/-- Local norm tests concern only orders n that can occur over E. -/
def LocalNorm (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D] (v : Place k)
    (n c : ℕ) : Prop :=
  n.totient ∣ 2 * Module.finrank ℚ P.E →
    ∀ (s : P.E) (ζ : ℂ), IsPrimitiveRoot ζ n → (s : ℂ) = ζ + ζ⁻¹ → NormRam P D v s c

theorem exclude_inversion (hp : ParallelTwo π) (hb : Belongs P π)
    (hi : P.Index 2) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (hU : IsRec (motivic π) v U)
    (hd : ∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1)
    (x : (weilInertia (ptV k v) U).range) (hx : 2 < orderOf x)
    (z : (ptV k v).W) (hz : z.val ∈ J (ptV k v) ∨ IsFrob (ptV k v).k (ptV k v).P z.val⁻¹)
    {c : ℕ} (hdz : (U.ρ z).det = c) (hn : LocalNorm P D v (orderOf x) c) :
    U.ρ z * x.val.val ≠ (x⁻¹).val.val * U.ρ z := by
  intro inv
  obtain ⟨ex,loc,_⟩ := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k
  let _ : NumberField P.E := (ex.form P).1
  let f := weilInertia (ptV k v) U
  have : Finite f.range := matInertia_finite (x := ptV k v) U
  let ρ : f.range →* Matrix (Fin 2) (Fin 2) ℂ := (Units.coeHom _).comp f.range.subtype
  have hin : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hdet (y : f.range) : (ρ y).det = 1 := by
    obtain ⟨w,rfl⟩ := f.rangeRestrict_surjective y
    exact hd (Subgroup.inclusion (in_weil_group (ptV k v)) w) w.property
  have hu := (Group.isUnit z).map U.ρ
  change U.ρ z * ρ x = ρ (x⁻¹) * U.ρ z at inv
  have hzt : (U.ρ z).trace = 0 := by
    by_contra h
    exact no_inversion_of_trace ρ hin x hx (U.ρ z) hu h inv
  have hxt : (ρ x * U.ρ z).trace = 0 := by
    by_contra h
    apply no_inversion_of_trace ρ hin x hx (ρ x * U.ρ z) (((Group.isUnit x).map ρ).mul hu) h
    rw [Matrix.mul_assoc, inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel]
  have hne : U.ρ z * ρ x ≠ ρ x * U.ρ z := by
    intro h
    have he := hin (hu.mul_right_cancel (h.symm.trans inv))
    have hs : x ^ 2 = 1 := by rw [pow_two]; exact (congrArg (x * ·) he).trans (mul_inv_cancel x)
    exact hx.not_ge (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hs))
  obtain ⟨ζ, hζ, hτ⟩ := Block.primitive_trace ρ hin hdet x
  have hpos := orderOf_pos x
  have hi' : IsIntegral P.E (ρ x).trace := by
    rw [hτ]
    exact ((hζ.isIntegral hpos).add (hζ.inv.isIntegral hpos)).tower_top
  obtain ⟨u, hu'⟩ := f.rangeRestrict_surjective x
  let w := Subgroup.inclusion (in_weil_group (ptV k v)) u
  have hρw : ρ x = U.ρ w := by rw [← hu']; rfl
  have hfix : ∀ σ : ℂ ≃+* ℂ, (∀ a : P.E, σ (a : ℂ) = (a : ℂ)) →
      σ (ρ x).trace = (ρ x).trace := by
    rw [hρw]
    exact self_conjugate_trace Results.words.1.2.2.2.1.classes hb (((loc P π hb).1 v).2) hp.1 U hU w
  obtain ⟨s, hs⟩ := descent_trace P.E (ρ x).trace hi' hfix
  have htot := GoodReduction.totient_dvd_twice_degree hpos.ne' hζ (hs.trans hτ)
  have norm := hn htot s ζ hζ (hs.trans hτ)
  rw [hρw] at hne hs hxt
  exact hne (pair_impossible hp hb hi M ll link hU w z u.property hz hdz (hd w u.property)
    hzt hxt hs.symm norm)

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.exclude_inversion

