import ESResults
import ESRestriction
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
namespace NumberFieldES.Upstream
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

/-- On an unramified parameter the commutator is trivial as its degree vanishes. -/
theorem commWeil_of_unr {x : LF} {U : WD x 2} (hu : U.Unr) : CommWeil U := by
  have hh (w : x.W) (h : deg w = 0) : U.ρ w = 1 := by
    have hn (z : Fin 2 → ℂ) : z ∈ U.inv := by rw [hu.2]; trivial
    apply Matrix.mulVec_injective
    funext z
    have hin : U.inv ≤ LinearMap.ker (U.ρ w - 1).mulVecLin :=
      iInf_le_of_le w (iInf_le _ h)
    have hz := LinearMap.mem_ker.mp (hin (hn z))
    rwa [mulVecLin_apply, sub_mulVec, sub_eq_zero] at hz
  intro u w
  have hz : deg (u * w * (w * u)⁻¹) = 0 := by
    simp [deg]
    <;> abel
  have e := hh _ hz
  have e' := congrArg (· * U.ρ (w * u)) e
  rw [← map_mul, inv_mul_cancel_right, one_mul, map_mul, map_mul] at e'
  exact e'

theorem Linked.principal_of_good (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hg : GoodReductionAt P.A v) : PrincipalAt P r ψ v := by
  have hu := (h.reduction v).1.mp hg
  have hc := commWeil_of_unr hu
  exact ⟨(h.reduction v).2.mpr hu.1, hu.1, hc, fun σ iso => not_sc ll σ iso hc,
    not_discrete hu.1 hc⟩
end NumberFieldES.Upstream
