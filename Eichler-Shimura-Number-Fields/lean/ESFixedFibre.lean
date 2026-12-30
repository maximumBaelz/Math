import ESWeilFibre
import ESExplicitLocal

/-!
# A common fibre for the covariant dual of a fixed Weil parameter

The determinant of geometric Frobenius on cohomology is the determinant of
arithmetic Frobenius on the covariant representation. We dualize both the
Weil action and monodromy. The explicit quaternion comparison avoids local
reciprocity assumptions in its numerical range.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (G Zb IsFrob)
open WeilDeligneTheory (Pt WeilDeligneRep₂)
open NumberFieldES.Conductor (J in_weil_group)
open NumberFieldES.Block
namespace NumberFieldES.Ramification

attribute [-instance] WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
local instance fibreField (x : Pt) : NumberField x.k where
  to_finiteDimensional := x.fd

/-- The contragredient Weil action and its dual monodromy. -/
def covariant (x : Pt) (U : WeilDeligneRep₂ x.k x.P ℂ 2) :
    WeilDeligneRep₂ x.k x.P ℂ 2 where
  ρ := {
    toFun := fun w => (U.ρ w⁻¹)ᵀ
    map_one' := by simp
    map_mul' := by intro a b; rw [_root_.mul_inv_rev, map_mul, transpose_mul] }
  N := -U.Nᵀ
  smooth := by
    obtain ⟨N, hN, hk⟩ := U.smooth
    refine ⟨N, hN, ?_⟩
    intro w hw hw'
    change (U.ρ w⁻¹)ᵀ = 1
    rw [hk w⁻¹ (Subgroup.inv_mem _ hw) (Subgroup.inv_mem _ hw'), transpose_one]
  nil := by
    obtain ⟨n, hn⟩ := U.nil
    refine ⟨n, ?_⟩
    rw [neg_pow, ← transpose_pow, hn, transpose_zero, mul_zero]
  rel := by
    intro w
    have h1 : U.ρ w⁻¹ * U.ρ w = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : U.ρ w * U.ρ w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have he := congrArg (fun M => U.ρ w⁻¹ * M * U.ρ w⁻¹) (U.rel w)
    rw [← Matrix.mul_assoc, h1, one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, h2, mul_one] at he
    change (U.ρ w⁻¹)ᵀ * -U.Nᵀ = _ • (-U.Nᵀ * (U.ρ w⁻¹)ᵀ)
    rw [mul_neg, neg_mul, ← transpose_mul, ← transpose_mul, he, transpose_smul, smul_neg]

theorem commute_of_covariant (x : Pt) (U : WeilDeligneRep₂ x.k x.P ℂ 2)
    (h : ∀ a b, (covariant x U).ρ a * (covariant x U).ρ b =
        (covariant x U).ρ b * (covariant x U).ρ a) :
    ∀ a b, U.ρ a * U.ρ b = U.ρ b * U.ρ a := by
  intro a b
  simpa [covariant, transpose_mul] using congrArg Matrix.transpose (h b⁻¹ a⁻¹)

/-- A realization on a common special fibre for a single fixed parameter.
The inertia group and both matrices are read directly from this parameter. -/
inductive FixedFibre (E D : Type) [Field E] [NumberField E] [Algebra E ℂ]
    [DivisionRing D] [CharZero D] [Algebra E D]
    (x : Pt) (U : WeilDeligneRep₂ x.k x.P ℂ 2) : Prop where
  | mk {S R V : Type} [Ring S] [Algebra ℚ S] [FiniteDimensional ℚ S]
      [Ring R] [Nontrivial R] [Algebra ℚ R] [Algebra E R] [IsScalarTower ℚ E R]
      [AddCommGroup V] [Module ℂ V] [Module ℚ V] [IsScalarTower ℚ ℂ V]
      {a b : ℚ} {p f : ℕ} (hp : p.Prime) (hpI : (p : Zb) ∈ x.P)
      (hq : p ^ f = Ideal.absNorm x.v.asIdeal) (ha : a < 0) (hb : b < 0)
      (hc : Module.finrank ℚ E = 1 ∨ (p^f = 2 ∨ p^f = 3 ∨ p^f = 8) ∨
        (p ≤ 5 ∧ (Module.finrank ℚ E ≤ 2 ∨ p^f = 4 ∨ p^f = 5 ∨ p^f = 9)))
      (F : G) (hF : IsFrob x.k x.P F)
      (A : Realization E ℂ D S R (weilInertia x (covariant x U)).range V
        (rationalQuaternion p a b hp ha hb) (p ^ f))
      (hI : ∀ u, A.r (A.X u) = u.val.val)
      (hj : A.r A.j = (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)⁻¹)ᵀ)

theorem FixedFibre.comm {E D : Type} [Field E] [NumberField E] [Algebra E ℂ]
    [DivisionRing D] [CharZero D] [Algebra E D] [FiniteDimensional ℚ D]
    [IsScalarTower ℚ E D] {x : Pt} {U : WeilDeligneRep₂ x.k x.P ℂ 2}
    (h : FixedFibre E D x U) (hD : Module.finrank E D = 4)
    (hd : ∀ w : x.W, w.val ∈ J x → (U.ρ w).det = 1)
    (hdet : ∀ (F : G) (hF : IsFrob x.k x.P F),
      (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)⁻¹).det = Ideal.absNorm x.v.asIdeal) :
    ∀ u v, U.ρ u * U.ρ v = U.ρ v * U.ρ u := by
  obtain ⟨hp, hpI, hq, ha, hb, hc, F, hF, A, hI, hj⟩ := h
  have hdI (u : _) : (A.r (A.X u)).det = 1 := by
    rw [hI]
    obtain ⟨w, rfl⟩ := (weilInertia x (covariant x U)).rangeRestrict_surjective u
    let z := Subgroup.inclusion (in_weil_group x) w
    change (U.ρ z⁻¹)ᵀ.det = 1
    rw [det_transpose]
    exact hd _ ((J x).inv_mem w.property)
  have hdj : (A.r A.j).det = Ideal.absNorm x.v.asIdeal := by
    rw [hj, det_transpose, hdet F hF]
  rw [← hq] at hdj
  apply commute_of_covariant x U
  exact (fibre_structure x hp hpI hq F hF (covariant x U)
    (explicit_comparison hp ha hb hc) (A.fibre hD hdI hdj) hI hj).2.2

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.covariant
#print axioms NumberFieldES.Ramification.FixedFibre.comm