import LieIntegralA
import LieTensorB
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical TensorProduct
namespace NumberFieldES.Lie.Lattice
open Rationalize
variable {K : Type} [Field K] {P : Pair K ℂ} {N : ℕ} (I : Lattice P N)

/-- Identify the centre of the integral endomorphism ring with the
endomorphisms commuting with every integral endomorphism in the upstream pair. -/
def toCentre (e : Z I.Integral) : P.A.Centre := by
  refine ⟨I.fn e.val, inferInstance, ?_⟩
  intro f hf
  let x : EndZ P := ⟨f, hf⟩
  have he := congrArg I.fn ((Subalgebra.mem_center_iff.mp e.property) (I.equiv.symm x))
  rw [fn_mul, fn_mul, fn_inv] at he
  exact he

def ofCentre (e : P.A.Centre) : Z I.Integral := by
  refine ⟨I.equiv.symm ⟨e.val, e.property.1⟩, Subalgebra.mem_center_iff.mpr ?_⟩
  intro x
  apply I.inj_fn
  rw [fn_mul, fn_mul, fn_inv]
  exact e.property.2 _ (I.mon x)

@[simp] theorem to_of (e : P.A.Centre) : I.toCentre (I.ofCentre e) = e :=
  Subtype.ext (I.fn_inv ⟨e.val, e.property.1⟩)

def phi : Z I.Integral →+* ℂ where
  toFun e := P.φ (I.toCentre e)
  map_one' := P.map_one _ I.fn_one
  map_add' a b := P.map_add _ _ _ (I.fn_add a b)
  map_mul' a b := (P.map_mul (I.toCentre b) (I.toCentre a) (I.toCentre (a * b))
    (I.fn_mul a b)).trans (mul_comm _ _)
  map_zero' := by
    have h := P.map_add (I.toCentre 0) (I.toCentre 0) (I.toCentre 0) (by
      change I.fn 0 = I.fn 0 * I.fn 0
      rw [← fn_add, add_zero])
    exact (add_left_cancel ((add_zero _).trans h)).symm

def phiQ : RatRing (Z I.Integral) →ₐ[ℚ] ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ ℂ) I.phi.toIntAlgHom
    (fun _ _ => Commute.all _ _)

theorem phiQ_emb (e : Z I.Integral) : I.phiQ (emb (Z I.Integral) e) = P.φ (I.toCentre e) := by
  change (algebraMap ℚ ℂ 1) * I.phi e = _
  rw [map_one, _root_.one_mul]
  rfl

theorem finite_center : Module.Finite ℤ (Z I.Integral) := by
  exact Module.Finite.of_injective (Z I.Integral).val.toLinearMap
    (fun _ _ h => Subtype.ext h)

theorem flat_center : Module.Flat ℤ (Z I.Integral) := by
  let S := (Z I.Integral).toSubmodule
  change Module.Flat ℤ S
  infer_instance

theorem finite_rat : FiniteDimensional ℚ (RatRing I.Integral) := by
  infer_instance

theorem finite_rat_center : FiniteDimensional ℚ (RatRing (Z I.Integral)) := by
  have := I.finite_center
  infer_instance

end NumberFieldES.Lie.Lattice
#print axioms NumberFieldES.Lie.Lattice.phiQ_emb
#print axioms NumberFieldES.Lie.Lattice.flat_center