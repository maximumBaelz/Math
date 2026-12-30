import ESStage
import ESDeter04
import LieFactorB

/-! The same matched pair, the same Hecke system, and the geometric input data. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Module NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place (IsRestriction)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (Rec lf EpsilonFactorFunction IsLocalLanglandsData)
open scoped Classical TensorProduct
noncomputable section
namespace NumberFieldES
open Upstream

variable {k : Fld} [NumberField k] {P : Pair k ℂ} [NumberField P.E] {D : Type}
    [DivisionRing D] [CharZero D] [Algebra P.E D] {π : CF k}

/-- Data required from semistable reduction and specialization of Tate modules.
A constituent of size two is treated with its actual central label. The
specialization is requested only after the determinant and potential good
reduction have been proved. -/
structure ReductionInput (P : Pair k ℂ) [NumberField P.E] (D : Type)
    [DivisionRing D] [CharZero D] [Algebra P.E D] : Prop where
  semistable : P.Index 2 → ∀ v, SemistableStage P D v
  fibre : P.Index 2 → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
      (t : Rep k ℓ 2) (m : ℕ),
      Constituent P.A (fun e => ι.symm (P.φ e)) m t →
      (∀ σ, (t σ).val.det = ESDeter.cyclo k ℓ σ) →
      ∀ v : Place k, (ℓ : 𝓞 k) ∉ v.asIdeal → PotentiallyGoodAt P.A v →
      ∀ R, IsRestriction t.toMonoidHom v R →
        Specialization P.E (PadicAlgCl ℓ) D _ R (Ideal.absNorm v.asIdeal)

theorem principal_of_reduction (M : Lie.RationalModel P D) (red : ReductionInput P D)
    (cheb : ESDeter.FiniteChebotarev k) (hp : ParallelTwo π)
    (hω : ESDeter.TrivialCentral π) (hP : Belongs P π) (hd : P.Index 2)
    (hv : topologicalKrullDim P.A.X.left = (2 * finrank ℚ P.E : ℕ))
    {r : Rec} {ψ : Fam k 2} (test : HasLocalTest P r ψ) (v : Place k) :
    PrincipalAt P r ψ v := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  have ex := (h.2.2.2.1 k).1
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ι⟩ := ex.complex ℓ
  obtain ⟨m, t, ht, hloc⟩ := test ℓ ι
  obtain ⟨⟨R, hR⟩, htest⟩ := hloc v away
  have hgood := potentially_good M hd hv (red.semistable hd v)
  have hdet := ESDeter.det_eq_cyclo cheb ESDeter.frobenius_exists
    (h.1.2 k).toCorrespondenceFinite h.2.2.1 hp hω hP
    (ι.symm.toRingHom.comp P.E.subtype) ht
  have stage := red.fibre hd ℓ ι t m ht hdet v away hgood R hR
  have hr : finrank ℚ D = 4 * finrank ℚ P.E := M.rank hd
  have : FiniteDimensional ℚ D := .of_finrank_pos (by rw [hr]; exact Nat.mul_pos (by decide) finrank_pos)
  exact htest R hR stage.comm

/-- All field factors at once. -/
def Splits (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D] (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra P.E L] (q : (P.E ⊗[ℚ] k) →ₐ[P.E] L),
    Function.Surjective q → Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin d) (Fin d) L)

/-- Both restrictions use the same family and the same pair. -/
theorem local_alternatives (M : Lie.RationalModel P D) (red : ReductionInput P D)
    (cheb : ESDeter.FiniteChebotarev k) (hp : ParallelTwo π) (hP : Belongs P π)
    {d : ℕ} (idx : P.Index d) (hd : d = 1 ∨ d = 2)
    (hv : topologicalKrullDim P.A.X.left = (d * finrank ℚ P.E : ℕ))
    (hl : ∀ τ, P.LieDim τ d) :
    Algebra.IsCentral P.E D ∧ finrank P.E D = d ^ 2 ∧ Splits P D d ∧
    ∃ a ε r, IsLocalLanglandsData a ε r ∧ ∃ ψ : Fam k 2, Linked ε r P π ψ ∧
      (d = 2 → ∀ v, PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0) ∧
      ((∃ v, (ψ.fin v).N ≠ 0) → d = 1) ∧
      (ESDeter.TrivialCentral π → d = 2 → ∀ v, PrincipalAt P r ψ v) ∧
      (ESDeter.TrivialCentral π → (∃ v t, (ψ.fin v).IsEssentiallyDiscreteParameter t) →
        d = 1) := by
  obtain ⟨a,ε,r,ll,ψ,link,test⟩ := local_test_from_gln hp hP
  refine ⟨M.central, M.relative_rank idx, fun L _ _ q hq ↦
    Lie.split_factor M L q hq (by omega) idx hl, a,ε,r,ll,ψ,link,?_⟩
  have good (h2 : d = 2) (v : Place k) : PotentiallyGoodAt P.A v ∧ (ψ.fin v).N = 0 := by
    subst d
    have g := potentially_good M idx hv (red.semistable idx v)
    exact ⟨g, (link.reduction v).2.mp g⟩
  have princ (hω : ESDeter.TrivialCentral π) (h2 : d = 2) (v : Place k) :
      PrincipalAt P r ψ v := by
    subst d
    exact principal_of_reduction M red cheb hp hω hP idx hv test v
  refine ⟨good, ?_, princ, ?_⟩
  · rintro ⟨v,hv'⟩
    exact hd.resolve_right fun h2 ↦ hv' (good h2 v).2
  · rintro hω ⟨v,t,hv'⟩
    exact hd.resolve_right fun h2 ↦ (princ hω h2 v).2.2.2.2 t hv'

end NumberFieldES

#print axioms NumberFieldES.principal_of_reduction
#print axioms NumberFieldES.local_alternatives
