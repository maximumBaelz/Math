import ESCohomTrace
import ESHOnePrimitive
import ESAdditionB
import ESNewtonTraces
import ESKunExterior
import ArbitraryES
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Polynomial CategoryTheory AlgebraicGeometry
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped Classical
namespace NumberFieldES.Taylor
open UnitarySimilitudeShimura (bc galMap)
open MainClauses.ArithmeticGeometry.Chow (H pull)
open NumberFieldES.Cohomology (addition fibreMap primitive finite_all high_zero zero_spanned pull_zero_trace spec_subsingleton)
variable {k : Fld} [NumberField k] {B : AbelianVariety k}
    {d : ℕ} {b : ℕ → ℕ} {L : ℕ → Place k → ℤ[X]} {v : Place k}

/-- Derive the exterior trace identities directly from the geometric
cohomology of the abelian variety and its group law. -/
theorem abelian_traces (hX : IsVariety d B.X.hom) (Z : Field.IsWeilSystem d B.X.hom b L)
    (hv : Field.HasGoodReduction d B.X.hom v) (hd : (L 1 v).natDegree = 2*d) :
    ExteriorTraces d (fun i => L i v) := by
  obtain ⟨ℓ,hℓ,away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have ex := (Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k).1
  obtain ⟨ι⟩ := ex.complex ℓ
  obtain ⟨p,g,hm,ho,hf⟩ := ex.frobenius v
  let X := bc B.X.hom (algebraMap k Qb)
  let _ : IsIntegral X := Cohomology.integral B
  have hY := Cohomology.variety B hX
  let _ : ∀ i, FiniteDimensional ℚ_[ℓ] (H ℓ X i) := finite_all hY ℓ
  have dim : Module.finrank ℚ_[ℓ] (H ℓ X 1) = 2*d :=
    (cohom_dimension hX Z ℓ 1).2.trans ((Z.monic 1 v hv).2.symm.trans hd)
  let bas := (Module.finBasis ℚ_[ℓ] (H ℓ X 1)).reindex (finCongr dim)
  let a : X ⟶ X := galMap B.X.hom (algebraMap k Qb) ((g⁻¹ : Gal(Qb/k)) : Qb →+* Qb)
  let m := addition B
  have prim := primitive (ℓ := ℓ) hY m.pb m.lp m.rq m.rp m.lq m.lm m.rm
  let A := NumberFieldES.Kun.ops hY m.pb m.rp m.rq m.rm prim (zero_spanned hY)
    (spec_subsingleton ℓ) (fun i hi => high_zero hY ℓ hi) bas a (pull_zero_trace hY ℓ a)
  exact A.exterior_traces (ι.toRingHom.comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) (fun i => L i v)
    (fun i r => frob_trace hX Z hv away ι i r p g hm ho hf) d
end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.abelian_traces
