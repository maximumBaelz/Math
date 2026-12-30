import ESAdditionB
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
noncomputable section
namespace NumberFieldES.Cohomology
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityAllWeights.EtaleCohomologyOfVarieties (IsVariety)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Smooth projective models over the localization are proper over
that localization, including in mixed characteristic. -/
theorem smooth_and_proper {R : Type} [CommRing R] {d : ℕ}
    {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} (h : IsVariety d f) :
    Smooth f ∧ IsProper f := by
  obtain ⟨hs,n,e,he,ef⟩ := h
  refine ⟨SmoothOfRelativeDimension.smooth (n := d) (f := f),?_⟩
  rw [← ef]
  let A := MvPolynomial (Fin (n+1)) R
  let G := MvPolynomial.homogeneousSubmodule (Fin (n+1)) R
  have hh : Function.Bijective (algebraMap R (G 0)) := by
    constructor
    · intro a b e
      apply (MvPolynomial.C_injective (σ := Fin (n+1)))
      exact congrArg Subtype.val e
    · intro a
      have ha := a.property
      change a.val ∈ MvPolynomial.homogeneousSubmodule (Fin (n+1)) R 0 at ha
      rw [MvPolynomial.homogeneousSubmodule_zero,Submodule.mem_one] at ha
      obtain ⟨c,hc⟩ := ha
      exact ⟨c,Subtype.ext hc⟩
  have hI : IsIso (CommRingCat.ofHom (algebraMap R (G 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hh
  have ht : IsScalarTower R (G 0) A := by
    constructor
    intro r g a
    change ((r • g.val) : MvPolynomial (Fin (n+1)) R) * a = r • (g.val * a)
    rw [smul_mul_assoc]
  have hA : Algebra.FiniteType (G 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (G 0) A
  have hP : IsProper (Proj.toSpecZero G) := inferInstance
  infer_instance
end NumberFieldES.Cohomology
#print axioms NumberFieldES.Cohomology.smooth_and_proper
