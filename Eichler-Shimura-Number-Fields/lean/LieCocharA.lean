import LieConstructC
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical TensorProduct
namespace NumberFieldES.Lie
open Rationalize

variable {K : Type} [Field K] (P : Pair K ℂ) (B : Type) [Ring B]

/-- A covariant action of integral endomorphisms. No action of E is required. -/
structure RawAction where
  act : EndZ P → B
  one : ∀ f, f.val = 𝟙 _ → act f = 1
  add : ∀ f g h, h.val = f.val * g.val → act h = act f + act g
  mul : ∀ f g h, h.val = g.val ≫ f.val → act h = act f * act g

namespace RawAction
variable {P B} {N : ℕ} {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]
    (M : RationalModel P D) (I : Lattice P N) (A : RawAction P B)

def onRing : I.Integral →+* B where
  toFun := A.act ∘ I.equiv
  map_one' := A.one _ I.fn_one
  map_add' a b := A.add _ _ _ (I.fn_add a b)
  map_mul' a b := A.mul _ _ _ (I.fn_mul a b)
  map_zero' := by
    have h := A.add (I.equiv 0) (I.equiv 0) (I.equiv 0) (by
      change I.fn 0 = I.fn 0 * I.fn 0
      rw [← I.fn_add, add_zero])
    exact (add_left_cancel ((add_zero _).trans h)).symm

def lift [Algebra ℚ B] : RatRing I.Integral →ₐ[ℚ] B :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ B) (A.onRing I).toIntAlgHom
    (fun _ _ => Algebra.commutes _ _)

theorem lift_emb [Algebra ℚ B] (x : I.Integral) :
    A.lift I (emb I.Integral x) = A.act (I.equiv x) := by
  change (algebraMap ℚ B 1) * A.onRing I x = _
  rw [map_one, _root_.one_mul]
  rfl

def original : RawAction P D := ⟨M.emb, M.one, M.add, M.mul⟩

theorem original_bijective : Function.Bijective ((original M).lift I) := by
  let ρ := (original M).lift I
  have he (x : I.Integral) : ρ (emb I.Integral x) = M.emb (I.equiv x) :=
    (original M).lift_emb I x
  constructor
  · apply (injective_iff_map_eq_zero ρ).mpr
    intro x hx
    obtain ⟨n, a, hn, ha⟩ := clear I.Integral x
    have hz : M.emb (I.equiv a) = M.emb (I.equiv 0) := by
      rw [← he, ← he, ha, map_nsmul, hx, smul_zero, map_zero, map_zero]
    have h0 := I.equiv.injective (M.inj hz)
    apply cancel I.Integral hn
    rw [← ha, h0, map_zero, smul_zero]
  · intro x
    obtain ⟨n, f, hn, hf⟩ := M.den x
    refine ⟨(n : ℚ)⁻¹ • emb I.Integral (I.equiv.symm f), ?_⟩
    change ρ _ = _
    rw [show ∀ (c : ℚ) (z : RatRing I.Integral), ρ (c • z) = c • ρ z from
      fun c z => map_smul ρ.toLinearMap c z, he, I.equiv.apply_symm_apply, hf,
      ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn)]

/-- Rationalize any integral endomorphism action on a rational algebra,
including actions where the centre need not act by scalars. -/
theorem rational [Algebra ℚ B] (h : P.A.EndRank N) :
    ∃ ρ : D →ₐ[ℚ] B, ∀ f, ρ (M.emb f) = A.act f := by
  obtain ⟨J⟩ := Lattice.ofRank h
  let u := AlgEquiv.ofBijective ((original M).lift J) (original_bijective M J)
  refine ⟨(A.lift J).comp u.symm.toAlgHom, ?_⟩
  intro f
  have he : u (emb J.Integral (J.equiv.symm f)) = M.emb f := by
    exact ((original M).lift_emb J _).trans (congrArg M.emb (J.equiv.apply_symm_apply f))
  change A.lift J (u.symm (M.emb f)) = _
  rw [← he, u.symm_apply_apply, A.lift_emb, J.equiv.apply_symm_apply]

def extendScalars {T : Type} [AddCommGroup T] (a : RawAction P (Module.End ℤ T)) :
    RawAction P (Module.End ℚ (ℚ ⊗[ℤ] T)) where
  act f := (a.act f).baseChange ℚ
  one f e := by rw [a.one f e, LinearMap.baseChange_one]
  add f g u e := by rw [a.add f g u e, LinearMap.baseChange_add]
  mul f g u e := by rw [a.mul f g u e, LinearMap.baseChange_mul]

end RawAction
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.RawAction.rational