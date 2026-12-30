import TaylorCohomology

/-!
# Equivariant projection of closed forms

We use the dual description of ordinary cohomology. Its identification
with geometric cohomology by Poincaré duality, including the appropriate
orientation system, remains an input to the geometric interpretation.
Orthogonal projection, its compatibility with Hecke operators and the
integration identity are proved here. There is no closed-range assumption.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open NumberField
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace NumberFieldES.Taylor

open scoped InnerProductSpace
section Hodge
variable {I Z D : Type}
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [AddCommGroup D] [Module ℂ D]

/-- A Hilbert space of closed L² forms with compact closed forms, exact forms
and the pairing against compact complementary cohomology. The ordinary
space will be the full linear dual of D via Poincaré duality. -/
structure ClosedForms (I Z D : Type)
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
    [AddCommGroup D] [Module ℂ D] where
  cob : Submodule ℂ Z
  small : Submodule ℂ Z
  integral : D →ₗ[ℂ] (Z →L[ℂ] ℂ)
  stokes : ∀ d z, z ∈ cob → integral d z = 0
  hecke : I → Z →L[ℂ] Z
  transpose : I → Module.End ℂ D
  exact_map : ∀ i z, z ∈ cob → hecke i z ∈ cob
  adjoint_map : ∀ i z, z ∈ cob → ContinuousLinearMap.adjoint (hecke i) z ∈ cob
  support : ∀ i z, z ∈ small → hecke i z ∈ small
  change_vars : ∀ i d z, integral d (hecke i z) = integral (transpose i d) z

namespace ClosedForms
variable (F : ClosedForms I Z D)

theorem harmonic_stable (i : I) (z : Z) (hz : z ∈ F.cobᗮ) :
    F.hecke i z ∈ F.cobᗮ := by
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro u hu
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hz _ (F.adjoint_map i u hu)

theorem projection_map (i : I) (z : Z) :
    F.cobᗮ.starProjection (F.hecke i z) = F.hecke i (F.cobᗮ.starProjection z) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (F.harmonic_stable _ _ (Submodule.starProjection_apply_mem _ _))
  rw [← map_sub, Submodule.orthogonal_orthogonal_eq_closure]
  have h : Set.MapsTo (F.hecke i) (↑F.cob : Set Z) ↑F.cob :=
    fun z hz => F.exact_map i z hz
  apply h.closure (F.hecke i).continuous
  have hz := Submodule.sub_starProjection_mem_orthogonal (K := F.cobᗮ) z
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hz
  exact hz

theorem integration_map (z : Z) (d : D) :
    F.integral d z = F.integral d (F.cobᗮ.starProjection z) := by
  rw [← sub_eq_zero, ← map_sub]
  have hz := Submodule.sub_starProjection_mem_orthogonal (K := F.cobᗮ) z
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hz
  have hs : (↑F.cob : Set Z) ⊆ (↑(LinearMap.ker (F.integral d).toLinearMap) : Set Z) :=
    fun z hz => F.stokes d z hz
  exact closure_minimal hs (F.integral d).isClosed_ker hz

def evaluate : Z →ₗ[ℂ] Module.Dual ℂ D where
  toFun z := {
    toFun := fun d => F.integral d z
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  map_add' := by intro z z'; ext d; simp
  map_smul' := by intro a z; ext d; simp

def comparison : Comparison I (Module.Dual ℂ D) F.small F.cobᗮ D where
  ordinary i := (F.transpose i).dualMap
  compact i := (F.hecke i).toLinearMap.restrict (F.support i)
  harmonic i := (F.hecke i).toLinearMap.restrict (F.harmonic_stable i)
  forget := F.evaluate.comp F.small.subtype
  project := F.cobᗮ.orthogonalProjectionOnto.toLinearMap.comp F.small.subtype
  forget_map i z := LinearMap.ext (fun d => F.change_vars i d z.val)
  project_map i z := Subtype.ext (F.projection_map i z.val)
  pairing x d := x d
  test d := (F.integral d).toLinearMap.comp F.cobᗮ.subtype
  duality _ h := LinearMap.ext h
  integration z d := F.integration_map z.val d

end ClosedForms
end Hodge

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.ClosedForms.comparison
#print axioms NumberFieldES.Taylor.ClosedForms.integration_map
#print axioms NumberFieldES.Taylor.ClosedForms.projection_map

