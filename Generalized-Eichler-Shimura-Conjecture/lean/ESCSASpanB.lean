import ESTateSplitB
/-! The image of a four-dimensional central division algebra spans
the full matrix algebra of any compatible two-dimensional representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Module
open scoped Classical TensorProduct
namespace NumberFieldES

theorem csa_span {E D F : Type} [Field E] [DivisionRing D] [Algebra E D]
    [Algebra.IsCentral E D] (hd : finrank E D = 4) [Field F] [Algebra E F]
    (ρ : D →+* Matrix (Fin 2) (Fin 2) F)
    (h : ∀ e, ρ (algebraMap E D e) = algebraMap F (Matrix (Fin 2) (Fin 2) F)
      (algebraMap E F e)) :
    Submodule.span F (Set.range ρ) = ⊤ := by
  have : FiniteDimensional E D := Module.finite_of_finrank_pos (by rw [hd]; decide)
  let g : D →ₐ[E] Matrix (Fin 2) (Fin 2) F := {
    toRingHom := ρ
    commutes' := by
      intro e
      exact (h e).trans (IsScalarTower.algebraMap_apply E F _ e).symm }
  let f : F ⊗[E] D →ₐ[F] Matrix (Fin 2) (Fin 2) F := Lie.extend g
  have hi : Function.Injective f.toLinearMap := TateAction.extension_injective g
  have he : finrank F (F ⊗[E] D) = finrank F (Matrix (Fin 2) (Fin 2) F) := by
    rw [Module.finrank_baseChange, hd, Module.finrank_matrix]
    simp
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := f.toLinearMap)).mp hi
  rw [eq_top_iff]
  intro y hy
  clear hy
  obtain ⟨t,rfl⟩ := hs y
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul x y =>
    have ha : f (x ⊗ₜ[E] y) = x • ρ y := by rw [Algebra.smul_def]; rfl
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)
end NumberFieldES
#print axioms NumberFieldES.csa_span