import ESTameTwo
import ESUntwist

/-!
# Positive conductor and the bad local polynomial

For a two-dimensional parameter with zero monodromy and trivial determinant
on inertia, any nonzero inertia-fixed vector forces the entire inertial
trace to be two. Thus positive conductor forces the invariant space to
vanish. This argument also works in residue characteristic two.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open NumberField Matrix Polynomial
open CharactersWithLocalConditions (Fld G Gal)
open WeilDeligneTheory (Pt LocalInertiaGroup WeilDeligneRep₂ ch subgroupExtendByZero₃ ptV)
open MainClauses.ArithmeticGeometry (IsLevel IsArtinExponent)
open MainClauses.ArithmeticGeometry.AbelianModularity (motivic)
open TotallyRealModularity.EllipticConductor
open AbelianMotives.ClassicalResults₂.WeightOneSystems (FormExponent IsRec)
open MainClauses.AbelianCuspForms (Place)
open AutomorphicTensorProduct (CF)
open scoped Classical

namespace NumberFieldES.Conductor

variable {x : Pt} {k : Fld} [NumberField k] {π : CF k} {v : Place k} {a : ℕ}

private theorem trace_two_of_fixed {A : Matrix (Fin 2) (Fin 2) ℂ}
    {z : Fin 2 → ℂ} (hz : z ≠ 0) (he : A *ᵥ z = z) (hd : A.det = 1) : A.trace = 2 := by
  rw [Matrix.trace, Fin.sum_univ_two]
  change A 0 0 + A 1 1 = _
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [Matrix.det_fin_two] at hd
  by_cases h : z 0 = 0
  · have h' : z 1 ≠ 0 := by
      intro he'
      apply hz
      funext i
      fin_cases i
      · exact h
      · exact he'
    apply mul_right_cancel₀ h'
    linear_combination (1 - A 0 0) * h1 + A 1 0 * h0 + z 1 * hd
  · apply mul_right_cancel₀ h
    linear_combination (1 - A 1 1) * h0 + A 0 1 * h1 + z 0 * hd

theorem inv_bot_of_pos (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (ha : IsArtinExponent (x := x) V a) (hpos : a ≠ 0) (hN : V.N = 0)
    (hW : J x ≤ x.W) (hd : ∀ g : x.W, g.val ∈ J x → (V.ρ g).det = 1) :
    V.inv = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  by_contra hn
  have ht (g : G) (hg : g ∈ J x) : ch V.ρ g = 2 := by
    unfold ch subgroupExtendByZero₃
    rw [dite_eq_left (hW hg)]
    apply trace_two_of_fixed hn _ (hd _ hg)
    let u : x.W := ⟨g, hW hg⟩
    have e := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hz u) hg
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at e
    exact e
  obtain ⟨⟨N, hlev⟩, h⟩ := ha
  have had : artin x N (ch V.ρ) = 0 := by
    unfold artin
    have hs : (∑ᶠ g : InertiaQuotientGroup x N, (iOf N x.P g.out : ℂ) *
        (ch V.ρ 1 - ch V.ρ g.out)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro g
      rw [ht _ (Subgroup.one_mem _), ht _ g.out.property, sub_self, mul_zero]
    rw [hs, zero_div]
  have hi : V.invN = V.inv := by simp [WeilDeligneRep₂.invN, hN]
  have e := h N hlev
  rw [hi, add_sub_cancel_right, had] at e
  apply hpos
  exact_mod_cast e

private theorem inv_eq_of_inertia {U V : WeilDeligneRep₂ x.k x.P ℂ 2}
    (hi : ∀ g : x.W, g.val ∈ J x → V.ρ g = U.ρ g) : U.inv = V.inv := by
  unfold WeilDeligneRep₂.inv
  refine iInf_congr fun g => iInf_congr fun hg => ?_
  rw [hi g hg]

theorem bad_inverse_local {n : ℕ} (hL : WeilDeligneTheory.T.ParFacts)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ n)
    (hr : IsRec π v U) (hf : U.inv = ⊥) (s : ℂ) :
    LocalLanglandsTheory.localLFactorInv {π} v s = 1 := by
  have hp : LocalLanglandsTheory.finiteParameter (ptV k v) {π} = π.f.par (ptV k v) :=
    Multiset.singleton_bind _ _
  have h0 : U.invN = ⊥ := by simp [WeilDeligneRep₂.invN, hf]
  unfold LocalLanglandsTheory.localLFactorInv
  refine Eq.trans (congrArg (fun A => SymmetricPowerDeduction.Loc.ParameterLFactorInv
    (l := WeilDeligneTheory.locOf (ptV k v)) A s) (hp.trans hr.2.symm)) ?_
  refine (hL.L (ptV k v) _ U s).trans ?_
  rw [WeilDeligneRep₂.InverseLFactor₂, h0, WeilDeligneTheory.detOn,
    dite_eq_left (by simp), LinearMap.det_eq_one_of_subsingleton]

theorem motivic_inv_bot (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hN : U.N = 0) (hd : ∀ g : (ptV k v).W, g.val ∈ J (ptV k v) → (U.ρ g).det = 1)
    (ha : FormExponent π v a) (hpos : a ≠ 0) : U.inv = ⊥ := by
  obtain ⟨V, hv, hn, _, hι⟩ := Untwist.untwist U hr (by decide) hN
  have hh := ha.2
  rw [hrk] at hh
  rw [inv_eq_of_inertia (x := ptV k v) hι]
  exact inv_bot_of_pos V (hh V hv) hpos hn (Results.words.1.2.2.1.2.1.le _).1
    (fun g hg => by rw [hι g hg]; exact hd g hg)

theorem motivic_bad_inverse (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hN : U.N = 0) (hd : ∀ g : (ptV k v).W, g.val ∈ J (ptV k v) → (U.ρ g).det = 1)
    (ha : FormExponent π v a) (hpos : a ≠ 0)
    {E : Subfield ℂ} (R : E[X])
    (hR : ∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s =
      R.eval₂ E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) : R = 1 := by
  have hf := motivic_inv_bot hrk U hr hN hd ha hpos
  apply Polynomial.map_injective E.subtype E.subtype.injective
  apply NumberFieldES.poly_eval (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  intro s
  rw [Polynomial.eval_map, ← hR, Polynomial.map_one, Polynomial.eval_one]
  exact bad_inverse_local Results.words.1.2.2.2.1.classes U hr hf s

theorem motivic_tame_two {p m : ℕ} (hrk : π.rk = 2)
    (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2) (hr : IsRec (motivic π) v U)
    (hN : U.N = 0) (hd : ∀ g : (ptV k v).W, g.val ∈ J (ptV k v) → (U.ρ g).det = 1)
    (ha : FormExponent π v a) (hpos : a ≠ 0) (hp : p.Prime) (hm : ¬ p ∣ m)
    (ht : ∀ g : (ptV k v).W, g.val ∈ J (ptV k v) → U.ρ g ^ m = 1)
    (weight : WildWeight (ptV k v) p) : a = 2 := by
  obtain ⟨V, hv, hn, _, hι⟩ := Untwist.untwist U hr (by decide) hN
  have hf := motivic_inv_bot hrk U hr hN hd ha hpos
  rw [inv_eq_of_inertia (x := ptV k v) hι] at hf
  exact form_two hrk V hv ha hf hp hm (fun g hg => by rw [hι g hg]; exact ht g hg) weight

end NumberFieldES.Conductor
