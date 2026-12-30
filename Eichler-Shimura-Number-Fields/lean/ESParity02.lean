import Global01
import ESFrobeniusGln
import WDRead02
import ESUntwist
import ESMatrixInertia
import Global08

/-! From a single covariant constituent to parity of the untwisted conductor. -/
open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place (IsRestriction)
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF)
open WeilDeligneTheory (ptV)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace NumberFieldES.Conductor
open Upstream
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
  {ℓ : ℕ} [Fact ℓ.Prime] {a m : ℕ} {t : Rep k ℓ 2}

theorem parity_of_constituent (hp : ParallelTwo π)
    (hlocal : LocalGlobalCompatibilityAt P π v) (ha : FormExponent π v a)
    (ι : PadicAlgCl ℓ ≃+* ℂ) (ht : Constituent P.A (fun e => ι.symm (P.φ e)) m t)
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (hf : ∀ g ∈ (ptV k v).P.inertia Gal(Qb/k), ∃ n : ℕ, 0 < n ∧
        (cohomology c t.toMonoidHom g)^n = 1)
    (hc : ∀ g ∈ (ptV k v).P.inertia Gal(Qb/k), ∀ h ∈ (ptV k v).P.inertia Gal(Qb/k),
        Commute (cohomology c t.toMonoidHom g) (cohomology c t.toMonoidHom h))
    (det : ∀ g ∈ (ptV k v).P.inertia Gal(Qb/k), (cohomology c t.toMonoidHom g).val.det = 1) :
    Even a := by
  obtain ⟨⟨V,hV⟩,⟨U,hU⟩,e⟩ :=
    hlocal.weilDeligne ℓ (ι.symm.toRingHom.comp P.E.subtype) c 2 m t ht
  have iso := e ι.symm (fun _ => rfl) V U hV hU
  have att := (hV.resolve_right (fun h => away h.1)).2
  let T := cohomology c t.toMonoidHom
  obtain ⟨fin,comm,d⟩ := matrix_inertia (P := (ptV k v).P) T ⟨hf,hc,det⟩
  obtain ⟨zero,formula⟩ := inertia_formula att fin (matrix_inertia_pow T)
  have tr := transfer (k := k) iso zero (by
      intro u w hu hw
      rw [formula u hu, formula w hw]
      exact (comm _ hu _ hw).eq) (by
      intro w hw
      rw [formula w hw]
      exact d _ hw)
  obtain ⟨V',hv',hn',hc',hd'⟩ := Untwist.motivic_to_unitary U hU tr.1 tr.2.1 tr.2.2
  exact form_even_inertia hp V' hv' ha hn' hc' hd'

def LiftInertia (k : Fld) [NumberField k] : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : Rep k ℓ 2) (v : Place k) R,
    IsRestriction t.toMonoidHom v R →
    ∃ c : Qb ≃ₐ[k] AlgebraicClosure k,
      ∀ g ∈ (ptV k v).P.inertia Gal(Qb/k), ∃ u, R u = t (c.autCongr g)

def TorsionInertia (P : Pair k ℂ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (m : ℕ) (t : Rep k ℓ 2),
    Constituent P.A (fun e => ι.symm (P.φ e)) m t → ∀ v : Place k, (ℓ : 𝓞 k) ∉ v.asIdeal →
    PotentiallyGoodAt P.A v → ∀ c : Qb ≃ₐ[k] AlgebraicClosure k,
    ∀ g ∈ (ptV k v).P.inertia Gal(Qb/k), ∃ n : ℕ, 0 < n ∧ (cohomology c t.toMonoidHom g)^n = 1

theorem even_at [NumberField P.E] {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    (M : Lie.RationalModel P D) (red : ReductionInput P D)
    (cheb : ESDeter.FiniteChebotarev k) (lift : LiftInertia k) (torsion : TorsionInertia P)
    (hp : ParallelTwo π) (hω : ESDeter.TrivialCentral π) (hP : Belongs P π)
    (idx : P.Index 2) (hd : topologicalKrullDim P.A.X.left = (2 * Module.finrank ℚ P.E : ℕ))
    (ha : FormExponent π v a) : Even a := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex, loc, _⟩ := h.2.2.2.1 k
  obtain ⟨_,_,_,_,_,_,test⟩ := local_test_from_gln hp hP
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ι⟩ := ex.complex ℓ
  obtain ⟨m,t,ht,hloc⟩ := test ℓ ι
  obtain ⟨⟨R,hR⟩,_⟩ := hloc v away
  obtain ⟨c, comp⟩ := lift ℓ t v R hR
  have good := potentially_good M idx hd (red.semistable idx v)
  have hdet := ESDeter.det_eq_cyclo cheb Frobenius.gln_frobenius
    (h.1.2 k).toCorrespondenceFinite h.2.2.1 hp hω hP
    (ι.symm.toRingHom.comp P.E.subtype) ht
  have step := red.fibre idx ℓ ι t m ht hdet v away good R hR
  have hr : Module.finrank ℚ D = 4 * Module.finrank ℚ P.E := M.rank idx
  have : FiniteDimensional ℚ D :=
    .of_finrank_pos (by rw [hr]; exact Nat.mul_pos (by decide) Module.finrank_pos)
  refine parity_of_constituent hp (((loc P π hP).1 v).2) ha ι ht away c
    (torsion ℓ ι m t ht v away good c) ?_ ?_
  · intro g hg b hb
    obtain ⟨x,hx⟩ := comp g hg
    obtain ⟨y,hy⟩ := comp b hb
    have hxy := step.comm x y
    rw [hx, hy] at hxy
    exact (show Commute (t (c.autCongr g)) (t (c.autCongr b)) from hxy).map
      (MainClauses.ArithmeticGeometry.inverseTranspose _ _)
  · have hm : (ptV k v).P.IsMaximal := (ptV k v).max
    refine ESDeter.det_cohomology_of_det_eq_cyclo hdet c ?_
    have he : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 Qb)), ← Ideal.mem_comap]
    change (ℓ : 𝓞 k) ∉ (ptV k v).P.under (𝓞 k)
    rwa [he]

end NumberFieldES.Conductor
#print axioms NumberFieldES.Conductor.parity_of_constituent
#print axioms NumberFieldES.Conductor.even_at
