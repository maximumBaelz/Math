import ESChartDet
import ESPeriodAuto

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open scoped Classical

namespace NumberFieldES.TateAction
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry (dual)
open LocalCorrespondence.LF (deg)
open NumberFieldES.Upstream (Linked inertia_power)
open scoped TensorProduct

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}


open PadicHodge
open MainClauses.ArithmeticGeometry.Ring (IsSplitting IsFontaineWeilDeligneWith
  FontaineDst semistableToDeRham semistableFrobenius mono DeRhamFiltrationTensor)


open MainClauses.ArithmeticGeometry (IsSemisimple IsIrreducible)
open MainClauses.ArithmeticGeometry.Ring (IsRep IsFontaineWeilDeligne)

open LocalCorrespondence (LF)
open MainClauses.ArithmeticGeometry.Place (WeilDeligne)

def DetRule (ψ : Fam k 2) (v : Place k) : Prop :=
  ∀ u : (lf v).W, deg u = -1 → ∃ m : ℕ, 0 < m ∧
    ((ψ.fin v).ρ u).det ^ m = (Ideal.absNorm v.asIdeal : ℂ) ^ m

theorem det_rule (link : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π) (hb : Belongs P π) (v : Place k) : DetRule ψ v :=
  fun u hu => ⟨1, Nat.one_pos, by simpa using link.geometric_det ll hp hω hb u hu⟩

private theorem exponent_sum {x : LF} (φ w : x.W) (n : ℕ) :
    deg (φ ^ n * w) = (n : ℤ) * deg φ + deg w := by
  change deg (φ ^ n) + deg w = _
  rw [← zpow_natCast]
  simp [deg]

theorem positive_det (hr : DetRule ψ v)
    (V : WeilDeligne (lf v) (PadicAlgCl ℓ) 2) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (hi : V.IsoAfter ι.toRingHom 1 (ψ.fin v))
    (ex : ∃ φ : (lf v).W, deg φ = -1) (w : (lf v).W) (hw : 0 ≤ deg w) :
    ∃ m : ℕ, 0 < m ∧ ((Ideal.absNorm v.asIdeal : PadicAlgCl ℓ) ^ (deg w).toNat *
       (V.ρ w).det)^m = 1 := by
  obtain ⟨X,_,f⟩ := hi
  have he (u : (lf v).W) : ((ψ.fin v).ρ u).det = ι ((V.ρ u).det) := by
    have hh := congrArg Matrix.det (f u)
    rw [_root_.one_zpow, Matrix.GeneralLinearGroup.coe_one, mul_one,det_mul,det_mul] at hh
    change _ = _ * (ι.toRingHom.mapMatrix (V.ρ u)).det at hh
    rw [← RingHom.map_det] at hh
    exact mul_right_cancel₀ (Units.ne_zero X.det) (hh.trans (mul_comm _ _))
  obtain ⟨φ,hφ⟩ := ex
  let n := (deg w).toNat
  have hn : (n : ℤ) = deg w := Int.toNat_of_nonneg hw
  have hh : deg (φ^(n+1)*w) = -1 := by rw [exponent_sum,hφ]; omega
  obtain ⟨m,hm,h1⟩ := hr φ hφ
  obtain ⟨r,hr',h2⟩ := hr _ hh
  let q : ℂ := Ideal.absNorm v.asIdeal
  have hq : q ≠ 0 := by
    have hpos := NumberField.HeightOneSpectrum.one_lt_absNorm v
    unfold q
    exact_mod_cast (show Ideal.absNorm v.asIdeal ≠ 0 by omega)
  have e1 : ((ψ.fin v).ρ φ).det ^ (m*r) = q ^ (m*r) := by rw [pow_mul,h1,← pow_mul]
  have e2 : ((ψ.fin v).ρ (φ^(n+1)*w)).det ^ (m*r) = q ^ (m*r) := by
    rw [Nat.mul_comm,pow_mul,h2,← pow_mul]
  rw [map_mul, map_pow, det_mul, det_pow, mul_pow, ← pow_mul, Nat.mul_comm (n+1),
    pow_mul, e1, pow_succ] at e2
  refine ⟨m*r, Nat.mul_pos hm hr', ι.injective ?_⟩
  rw [map_pow,map_one,map_mul,map_pow,map_natCast,← he w,mul_pow,← pow_mul,
    Nat.mul_comm (deg w).toNat,pow_mul]
  apply mul_left_cancel₀ (pow_ne_zero (m*r) hq)
  rw [mul_one,← mul_assoc,mul_comm (q^(m*r))]
  exact e2
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.positive_det
