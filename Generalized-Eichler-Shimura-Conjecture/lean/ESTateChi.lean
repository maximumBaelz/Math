import ESOne
import ESRosatiTrace

/-!
# Determinants of all two-dimensional Tate constituents

The determinant comparison uses the cofinite Satake identity and
Chebotarev density in ESDeter. Its value agrees with the multiplier
on the full rational Tate module under extension of scalars.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open Filter

namespace NumberFieldES.Definite

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ d : ℕ} [Fact ℓ.Prime] {t : Rep k ℓ 2}

theorem det_cyclotomic (hω : Trivial π) (hP : Belongs P π)
    (lam : P.E →+* PadicAlgCl ℓ)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t) (g : GaloisGroup k) :
    (t g).val.det = algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
      (cyclotomicCharacter (AlgebraicClosure k) ℓ g.toRingEquiv).val := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex,loc,_⟩ := h.2.2.2.1 k
  obtain ⟨c⟩ := ex.closure
  have hrk : 2 = π.rk := ((loc P π hP).2 ℓ lam c 2 d t ht).1
  have hs : ∀ᶠ v in cofinite, (satI {π} v).card = 2 := by
    obtain ⟨w,hw⟩ := ((h.2.2.1 k).2.1 π).mp hP.1
    obtain ⟨hr,_,_⟩ := (h.2.2.1 k).2.2 w π hw
    filter_upwards [hw.2,w.sat] with v he hv
    exact (congrArg Multiset.card he).trans (hv.1.trans (hr.symm.trans hrk.symm))
  exact ESDeter.det_eq_cyclo_system ESDeter.finite_chebotarev Frobenius.gln_frobenius
    hs (ESDeter.trivialCentral_of_isCC hP.1.1 hω) hP.2 ((h.1.2 k).compatible P) lam ht g

theorem det_chi (hω : Trivial π) (hP : Belongs P π)
    (lam : P.E →+* PadicAlgCl ℓ)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t) (g : GaloisGroup k) :
    (t g).val.det = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (chi ℓ g) := by
  rw [det_cyclotomic hω hP lam ht]
  exact IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) _

end NumberFieldES.Definite

#print axioms NumberFieldES.Definite.det_chi
