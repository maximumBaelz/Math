import ESIdentify
import ESRankTwo
import ESWeilDegree
import ESTatePGlnA
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical
open scoped TensorProduct
open Module
namespace NumberFieldES
open Upstream Conductor
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

variable {d : ℕ} {I : Ideal (𝓞 k)} {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
open WeilDeligneTheory (Pt)
open Ramification (parameter_determinants)

section
attribute [-instance] WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
local instance degField (x : Pt) : NumberField x.k where
  to_finiteDimensional := x.fd

theorem geometric_trace {x : Pt} (U : WeilDeligneRep₂ x.k x.P ℂ 2)
    (w : x.W) (hw : WeilDeligneTheory.deg x.k x.P w.val = -1)
    (hn : U.N ≠ 0) :
    (Ideal.absNorm x.v.asIdeal : ℂ) * (U.ρ w).trace ^ 2 =
      ((Ideal.absNorm x.v.asIdeal : ℂ) + 1)^2 * (U.ρ w).det := by
  have hq : GaloisComparison.qq x.k x.P = Ideal.absNorm x.v.asIdeal := by
    unfold GaloisComparison.qq
    rw [x.ov]
    rfl
  have hq1 : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 1 := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm x.v).ne'
  have hq0 : (Ideal.absNorm x.v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm x.v)).ne'
  have hd : (U.ρ w).det ≠ 0 := by
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Group.isUnit w |>.map U.ρ)).ne_zero
  have he := U.rel w
  rw [hw, hq, _root_.zpow_neg_one] at he
  apply NumberFieldES.Linear.trace_constraint _ _ _ hq1 hd _ hn
  rw [he,smul_inv_smul₀ hq0]

end

/-- At an actual motivic parameter with trivial central character, nonzero
monodromy forces the square of the geometric trace to equal (q+1)^2. -/
theorem extreme_trace (hp : ParallelTwo π) (hw : Trivial π) (hP : Belongs P π)
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (hu : IsRec (motivic π) v U) {F : G} (hF : IsFrob (ptV k v).k (ptV k v).P F)
    (hn : U.N ≠ 0) :
    (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace ^ 2 =
      ((Ideal.absNorm v.asIdeal : ℂ) + 1)^2 := by
  let w := (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹
  have he := geometric_trace (x := ptV k v) U w (Ramification.deg_inverse_frob _ hF) hn
  have hd : (U.ρ w).det = (Ideal.absNorm v.asIdeal : ℂ) :=
    (parameter_determinants hp hw hP hu).2 F hF
  have hq0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  rw [hd,mul_comm _ (Ideal.absNorm v.asIdeal : ℂ)] at he
  exact mul_left_cancel₀ hq0 he

/-- Numerical evidence needed only at the place in question.
No geometric assumptions on the reduction of the variety occur. -/
theorem by_trace (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ) (hw : Trivial π)
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2} (hu : IsRec (motivic π) v U)
    {F : G} (hF : IsFrob (ptV k v).k (ptV k v).P F)
    (hs : (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace ^ 2 ≠
      ((Ideal.absNorm v.asIdeal : ℂ) + 1)^2) :
    PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0 := by
  have hz : U.N = 0 := Classical.byContradiction fun hn =>
    hs (extreme_trace hp hw h.matched.1 hu hF hn)
  have good := (link.good_iff_motivic ll h.matched.1 U hu).mpr hz
  exact ⟨good,(link.reduction v).2.mp good⟩

/-- The strict inequality below follows in particular from the
usual square-root bound on the size of the geometric trace. -/
theorem not_extreme {q : ℕ} (hq : 1 < q) (t : ℂ)
    (ht : ‖t‖ ≤ 2 * Real.sqrt q) : t^2 ≠ ((q : ℂ)+1)^2 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hne : Real.sqrt q ≠ 1 := by intro he; rw [he,one_pow] at hsq; linarith
  have hh : ‖t‖ < (q : ℝ)+1 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  intro he
  have he' := congrArg norm he
  have hnorm : ‖(q : ℂ)+1‖ = (q : ℝ)+1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [norm_pow,norm_pow,hnorm] at he'
  nlinarith [norm_nonneg t]

def Moderate (π : CF k) (v : Place k) : Prop :=
  ∃ (U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2),
    IsRec (motivic π) v U ∧ ∃ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
      (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).trace ^ 2 ≠
      ((Ideal.absNorm v.asIdeal : ℂ) + 1)^2

theorem Moderate.good (hm : Moderate π v) (hp : ParallelTwo π)
    (h : ArithmeticData π P d I) (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hw : Trivial π) : PotentiallyGoodAt P.A v := by
  obtain ⟨U,hu,F,hF,hs⟩ := hm
  exact (by_trace hp h ll link hw hu hF hs).1

end NumberFieldES
#print axioms NumberFieldES.not_extreme
#print axioms NumberFieldES.geometric_trace
#print axioms NumberFieldES.by_trace