import ESRatioB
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
def delta : GL (Fin 2) ℂ →* GL (Fin 1) ℂ :=
    (GeneralLinearGroup.scalar _).comp GeneralLinearGroup.det

theorem delta_entry (g : GL (Fin 2) ℂ) :
    (delta g).val 0 0 = g.val.det := by
  change (Matrix.scalar _ g.val.det) 0 0 = _
  simp

theorem algebraic : MainClauses.ArithmeticGeometry.FunctorialOperations.IsAlgebraic delta := by
  let S := MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.regularFunctionsGL (Fin 2)
  have gen (i j : Fin 2) : (fun g : GL (Fin 2) ℂ => g.val i j) ∈ S :=
    Algebra.subset_adjoin (Or.inl ⟨i,j,rfl⟩)
  intro i j
  fin_cases i
  fin_cases j
  change (fun g : GL (Fin 2) ℂ => (delta g).val 0 0) ∈ S
  simp only [delta_entry, det_fin_two]
  exact S.sub_mem (S.mul_mem (gen 0 0) (gen 1 1)) (S.mul_mem (gen 0 1) (gen 1 0))

def exponents (i : Fin 2) : ℤ := i.val
theorem expHT : Finset.univ.val.map exponents = (0 : ℤ) ::ₘ 1 ::ₘ 0 := by
  rfl

def scale : ℂˣ := Units.mk0 2 (by norm_num)
def sample : GL (Fin 2) ℂ := (show IsUnit (diagonal (fun b => (scale : ℂ) ^ exponents b)) from by
  rw [Matrix.isUnit_iff_isUnit_det, det_fin_two]
  simp [exponents, scale]).unit

omit [NumberField k] in
theorem weights {ρ : AdicRepresentation k ℓ 2} {τ : AdicRepresentation k ℓ 1}
    {e : AlgebraicClosure k →+* PadicAlgCl ℓ}
    (hp : HasWeights ρ e (Finset.univ.val.map exponents))
    (hh : ∃! h, HasWeights τ e h)
    (formula : ∀ (a : Fin 2 → ℤ) h, HasWeights ρ e (Finset.univ.val.map a) → HasWeights τ e h →
      ∀ (z : ℂˣ) (g : GL (Fin 2) ℂ), g.val = diagonal (fun b => (z : ℂ) ^ a b) →
        (delta g).val.trace = (h.map fun b => (z : ℂ) ^ b).sum) :
    HasWeights τ e ((1 : ℤ) ::ₘ 0) := by
  obtain ⟨h,hh,_⟩ := hh
  obtain ⟨_,m,rfl,_⟩ := id hh
  have he := formula exponents _ hp hh scale sample rfl
  rw [trace_fin_one,delta_entry] at he
  change (diagonal (fun b => (scale : ℂ) ^ exponents b)).det = _ at he
  have hu : (Finset.univ : Finset (Fin 1)).val = 0 ::ₘ 0 := rfl
  rw [det_fin_two,hu] at he
  simp [exponents, scale] at he
  have hn : (2 : ℝ) ^ (1 : ℤ) = (2 : ℝ) ^ m 0 := by
    apply Complex.ofReal_injective
    simpa using he
  have hm : (1 : ℤ) = m 0 := (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective hn
  rw [hu] at hh
  simpa [← hm] using hh

theorem fin {χ : Fam k 1} (hc : IsLift delta ψ χ)
    (u : (lf v).W) : ((χ.fin v).ρ u).det = ((ψ.fin v).ρ u).det := by
  obtain ⟨X,h,_⟩ := hc.fin v
  have hu : IsUnit ((ψ.fin v).ρ u) := (Group.isUnit u).map _
  have eq := congrArg Matrix.det (h u hu.unit rfl)
  rw [det_mul,det_mul,det_fin_one (delta _).val,delta_entry] at eq
  exact mul_right_cancel₀ (Units.ne_zero X.det) (eq.trans (mul_comm _ _))

theorem norm_twist {χ χ' : Fam k 1} (ht : IsTwist 1 χ χ')
    (u : (lf v).W) (hu : deg u = -1) :
    ((χ'.fin v).ρ u).det = (Ideal.absNorm v.asIdeal : ℂ)⁻¹ * ((χ.fin v).ρ u).det := by
  obtain ⟨_,j,hj,hh⟩ := ht.1 v
  have he : LinearMap.range (j ()).mulVecLin = ⊤ := by simpa using hj
  have hne : (j ()).det ≠ 0 := by
    rw [det_fin_one]
    intro hz
    have hz' : j () = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      exact hz
    simp [hz'] at he
  have hh' := congrArg Matrix.det ((hh ()).2 u)
  rw [det_mul,det_smul,det_mul,Fintype.card_fin,pow_one] at hh'
  apply mul_right_cancel₀ hne
  rw [hh',mul_comm (j ()).det, ← mul_assoc, LocalCorrespondence.LF.nrm,hu]
  simp [Complex.cpow_neg_one, LF.q, lf]
end DetLift
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.DetLift.weights
#print axioms NumberFieldES.TateAction.DetLift.norm_twist
