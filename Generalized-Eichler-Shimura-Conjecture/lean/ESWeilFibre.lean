import ESWeilRamification
import ESComparison
import ESRealizationA

/-!
# The local obstruction on a Weil–Deligne parameter

There is no hypothesis about a local group extension, its topology, a
Frobenius action on a tame quotient or the cardinality of inertia. These
data are supplied directly by the parameter on the chosen Weil group.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open NumberField
open CharactersWithLocalConditions (G Zb IsFrob)
open WeilDeligneTheory (Pt WeilDeligneRep₂)
open NumberFieldES.Conductor (J in_weil_group)
open ESFrobenius
open NumberFieldES.Block
namespace NumberFieldES.Ramification

attribute [-instance] WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
local instance (x : Pt) : NumberField x.k where
  to_finiteDimensional := x.fd

variable {Ω : Type} [Field Ω] {x : Pt}

abbrev weilInertia (x : Pt) (U : WeilDeligneRep₂ x.k x.P Ω 2) :=
  (U.ρ.comp (Subgroup.inclusion (in_weil_group x))).toHomUnits

variable {E D S R : Type} [Field E] [NumberField E] [CharZero Ω] [IsAlgClosed Ω]
  [Algebra E Ω] [DivisionRing D] [CharZero D] [Algebra E D]
  [FiniteDimensional ℚ D] [IsScalarTower ℚ E D]
  [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R] [Algebra E R] [Algebra ℚ R]

theorem fibre_structure (x : Pt) {p f : ℕ} (hp : p.Prime) (hpI : (p : Zb) ∈ x.P)
    (hq : p^f = Ideal.absNorm x.v.asIdeal)
    (F : G) (hF : IsFrob x.k x.P F) (U : WeilDeligneRep₂ x.k x.P Ω 2)
    {H : CSA.{0,0} ℚ} (compare : Comparison E Ω H p f)
    (A : Fibre E Ω D S R (weilInertia x U).range H (p ^ f))
    (hI : ∀ u, A.r (A.X u) = u.val.val)
    (hj : A.r A.j = U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)) :
    IsCyclic (weilInertia x U).range ∧
      ordCompl[p] (Nat.card (weilInertia x U).range) ∣ p^f - 1 ∧
      ∀ u v, U.ρ u * U.ρ v = U.ρ v * U.ρ u := by
  let _ : Fact p.Prime := ⟨hp⟩
  let ρ := weilInertia x U
  let r := (Units.coeHom _).comp ρ.range.subtype
  let j := U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)
  obtain ⟨hfin, hunit, φ, W, hn, hw, hc, ht, he⟩ := weil_action x hp hpI F hF U
  have hi : Function.Injective r := fun _ _ h => Subtype.ext (Units.ext h)
  have hd (u : ρ.range) : (r u).det = 1 := (congrArg Matrix.det (hI u).symm).trans (A.det u)
  have hcyc : IsCyclic ρ.range := ESWild.inertia_cyclic r hi hd W hw
    (A.inertia_obstruction hp compare)
  have hno (u : ρ.range) (hu : obstructionOrder (orderOf u))
      (ha : p ∣ orderOf u ∨ orderOf u ∣ p^f + 1) : φ u ≠ u⁻¹ := by
    intro e
    apply A.frobenius_obstruction hp compare u hu ha
    apply faithful_base A.r A.base
    rw [map_mul, map_mul, hI, hI, hj, ← e]
    exact he u
  rw [← hq] at ht
  obtain ⟨_, hjc, hdiv⟩ := frobenius_on_cyclic hp r hi hd W hw φ j hunit he ht hno
  exact ⟨hcyc, hdiv, weil_commute x F hF U hcyc (fun u => (hjc u).eq)⟩

/-- Geometric comparison at a single finite place. Only the realization of
the two operators on a common fibre enters, together with reciprocity for
the quaternion algebra and the two computed determinants. -/
theorem realization_structure (x : Pt) {p f : ℕ} (hp : p.Prime) (hpI : (p : Zb) ∈ x.P)
    (hq : p^f = Ideal.absNorm x.v.asIdeal)
    (F : G) (hF : IsFrob x.k x.P F) (U : WeilDeligneRep₂ x.k x.P Ω 2)
    {a b : ℚ} {ha : a ≠ 0} {hb : b ≠ 0}
    (reciprocity : Brauer.ClassFieldInput p (symbolCSA a b ha hb))
    [FiniteDimensional ℚ S] [IsScalarTower ℚ E R]
    {V : Type} [AddCommGroup V] [Module Ω V] [Module ℚ V] [IsScalarTower ℚ Ω V]
    (A : Realization E Ω D S R (weilInertia x U).range V (symbolCSA a b ha hb) (p^f))
    (hD : Module.finrank E D = 4)
    (hI : ∀ u, A.r (A.X u) = u.val.val)
    (hj : A.r A.j = U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W))
    (hd : ∀ g : x.W, g.val ∈ J x → (U.ρ g).det = 1)
    (hdet : (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)).det = Ideal.absNorm x.v.asIdeal) :
    IsCyclic (weilInertia x U).range ∧
      ordCompl[p] (Nat.card (weilInertia x U).range) ∣ p^f - 1 ∧
      ∀ u v, U.ρ u * U.ρ v = U.ρ v * U.ρ u := by
  have hdI (u : (weilInertia x U).range) : (A.r (A.X u)).det = 1 := by
    rw [hI]
    obtain ⟨w, rfl⟩ := (weilInertia x U).rangeRestrict_surjective u
    exact hd (Subgroup.inclusion (in_weil_group x) w) w.property
  have hdj : (A.r A.j).det = (p ^ f : ℕ) := by
    rw [hj, hdet, hq]
  exact fibre_structure x hp hpI hq F hF U
    (comparison_of_local_theory E Ω hp reciprocity.localTheory)
    (A.fibre hD hdI hdj) hI hj

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.fibre_structure
#print axioms NumberFieldES.Ramification.realization_structure