import ESTaylorArithmetic

/-!
# The local fixed-vector comparison in TaylorCohomology from gln

The compact subgroup conventions in the two modules give the same subgroup.
This lets the isobaric dictionary determine the fixed-vector minimum, so
only existence of level vectors is needed from the spectral decomposition.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Filter Polynomial IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace NumberFieldES.Taylor
open NumberFieldES.Conductor
variable {k : Fld} [NumberField k] {π : CF k} {N : Ideal (𝓞 k)}

/-- The compact subgroup defined by integral entries and inverse entries
coincides with the image of GLₙ over the local valuation ring. -/
theorem compact_eq (v : Place k) (n : ℕ) :
    RamanujanSelberg.KO v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    apply Subgroup.subset_closure
    constructor
    · intro i j
      exact Valued.toNormedField.norm_le_one_iff.mpr (g.val i j).property
    · intro i j
      exact Valued.toNormedField.norm_le_one_iff.mpr ((g⁻¹).val i j).property
  · apply (Subgroup.closure_le _).mpr
    rintro g ⟨hg,hi⟩
    let R := v.adicCompletionIntegers k
    let A : Matrix (Fin n) (Fin n) R := fun i j =>
      ⟨g.val i j, Valued.toNormedField.norm_le_one_iff.mp (hg i j)⟩
    let B : Matrix (Fin n) (Fin n) R := fun i j =>
      ⟨(g⁻¹).val i j, Valued.toNormedField.norm_le_one_iff.mp (hi i j)⟩
    have hinj : Function.Injective R.subtype := fun _ _ h => Subtype.ext h
    have hA : A.map R.subtype = g.val := rfl
    have hB : B.map R.subtype = (g⁻¹).val := rfl
    have hab : A * B = 1 := by
      apply Matrix.map_injective hinj
      dsimp only
      rw [Matrix.map_mul (f := R.subtype), hA, hB,
        Matrix.map_one R.subtype (map_zero _) (map_one _)]
      exact g.val_inv
    have hba : B * A = 1 := by
      apply Matrix.map_injective hinj
      dsimp only
      rw [Matrix.map_mul (f := R.subtype), hA, hB,
        Matrix.map_one R.subtype (map_zero _) (map_one _)]
      exact g.inv_val
    exact ⟨⟨A,B,hab,hba⟩, Matrix.GeneralLinearGroup.ext (fun _ _ => rfl)⟩

/-- The local fixed-vector minimum is already implied by the gln
dictionary on the corresponding isobaric singleton. -/
theorem newvectors_from_dictionary (D : MainClauses.ArithmeticGeometry.Dict.OverField k)
    (hu : π.f.Unitary) : Newvectors π := by
  have hunit : AutomorphicTensorProduct.Unit {π} := by
    intro σ hσ
    rw [Multiset.mem_singleton.mp hσ]
    exact hu
  obtain ⟨Y, hy, _⟩ := D.bijection.2 {π} hunit
  have hm := (D.members _ _).mp hy
  obtain ⟨Z,zs,hz,_,_⟩ := Multiset.rel_cons_right.mp hm
  obtain ⟨σ,hπ,_,hrep⟩ := (D.cuspidal Z π).mp hz
  obtain ⟨I,hI,_⟩ := exact_from_dictionary D π hu
  intro v
  have he : orderAt I v = Z.conductor v := by
    rw [hI.order_eq_conductor (D.isobaric {Z} {π} hz)]
    simp [GeneralLinearForms.MainStatements₂.Isobaric.conductor]
  have iff_m (m : ℕ) : orderAt I v ≤ m ↔ LocalVector π v m := by
    rw [he, hrep.newform v m, compact_eq v Z.n, hπ]
    rfl
  exact ⟨orderAt I v, hI.2 v, (iff_m _).mp le_rfl, fun m hm => (iff_m m).mpr hm⟩

/-- Casselman minimality can be omitted from the classical spectral input. -/
theorem cuspData_of_vectors (D : MainClauses.ArithmeticGeometry.Dict.OverField k)
    (hr : π.rk = 2) (hc : AutomorphicRepresentationsGL.Cen π.f.1 0)
    (hw : π.f.Wt (fun _ _ => 0)) (hv : ∀ v : Place k, LocalVector π v (multiplicity v.asIdeal N)) :
    CuspData N π :=
  ⟨hr, hc, hw, hv, newvectors_from_dictionary D ⟨0, rfl, hc⟩⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.compact_eq
#print axioms NumberFieldES.Taylor.newvectors_from_dictionary
#print axioms NumberFieldES.Taylor.cuspData_of_vectors

