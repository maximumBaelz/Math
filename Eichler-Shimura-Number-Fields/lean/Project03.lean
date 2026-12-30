import Mathlib

/-! A single isotypic block inherits faithfulness over the embedding field. -/
noncomputable section
open scoped Classical TensorProduct
open TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NumberFieldES.Block

variable {E Ω R V : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω] [Algebra E Ω]
    [AddCommGroup R] [Module ℚ R] [Module E R] [IsScalarTower ℚ E R]
    [AddCommGroup V] [Module Ω V] [Module ℚ V] [IsScalarTower ℚ Ω V]

/-- Faithfulness after scalar extension over the rationals is tested by the
    whole family of embedding blocks. No individual block is assumed faithful. -/
theorem single_faithful
    (f : (E →ₐ[ℚ] Ω) → (R →ₗ[ℚ] V))
    (wt : ∀ τ (e : E) (x : R), f τ (e • x) = τ e • f τ x)
    (joint : ∀ z : Ω ⊗[ℚ] R, (∀ τ, (f τ).liftBaseChange Ω z = 0) → z = 0)
    [Module E V] [IsScalarTower E Ω V] (r : R →ₗ[E] V)
    (hr : ∀ x, f (IsScalarTower.toAlgHom ℚ E Ω) x = r x) :
    Function.Injective (r.liftBaseChange Ω) := by
  let a := IsScalarTower.toAlgHom ℚ E Ω
  let l := (TensorProduct.mk E Ω R 1).restrictScalars ℚ
  let p := l.liftBaseChange Ω
  have ev (b : Ω) (x : R) : p (b ⊗ₜ[ℚ] x) = b ⊗ₜ[E] x := by
    change b • ((1 : Ω) ⊗ₜ[E] x) = _
    rw [smul_tmul', smul_eq_mul, mul_one]
  have surj : Function.Surjective p := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b x => exact ⟨b ⊗ₜ[ℚ] x,ev b x⟩
    | add u v hu hv =>
      obtain ⟨x,rfl⟩ := hu
      obtain ⟨y,rfl⟩ := hv
      exact ⟨x+y,map_add p x y⟩
  let op (e : E) := TensorProduct.map (LinearMap.id : Ω →ₗ[ℚ] Ω)
    ((e • (LinearMap.id : R →ₗ[E] R)).restrictScalars ℚ)
  have eop (e : E) (b : Ω) (x : R) : op e (b ⊗ₜ[ℚ] x) = b ⊗ₜ[ℚ] (e • x) := rfl
  have pe (e : E) (z : Ω ⊗[ℚ] R) : p (op e z) = a e • p z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, smul_add]
    | tmul b x =>
      rw [eop,ev,ev,← smul_tmul,← smul_tmul']
      exact congrArg (fun c : Ω => c ⊗ₜ[E] x) (Algebra.smul_def e b)
  let F (τ : E →ₐ[ℚ] Ω) := (f τ).liftBaseChange Ω
  have act (e : E) (τ : E →ₐ[ℚ] Ω) (z : Ω ⊗[ℚ] R) :
      F τ (op e z) = τ e • F τ z := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, smul_add]
    | tmul b x =>
      rw [eop]
      change b • f τ (e • x) = τ e • b • f τ x
      rw [wt, smul_comm]
  have ea (z : Ω ⊗[ℚ] R) : F a z = r.liftBaseChange Ω (p z) := by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | tmul b x =>
      rw [ev]
      exact congrArg (b • ·) (hr x)
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro y hy
  by_contra hn
  obtain ⟨z,rfl⟩ := surj y
  have kill (S : Finset (E →ₐ[ℚ] Ω)) (h : a ∉ S) :
      ∃ u, p u ≠ 0 ∧ F a u = 0 ∧ ∀ τ ∈ S, F τ u = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨z,hn,(ea z).trans hy,by simp⟩
    | @insert τ S _ ih =>
      obtain ⟨u,hu,ha,hs⟩ := ih (fun he => h (Finset.mem_insert_of_mem he))
      have hn' : a ≠ τ := fun he => h (Finset.mem_insert.mpr (.inl he))
      obtain ⟨e,he⟩ := Function.ne_iff.mp (show (⇑a) ≠ (⇑τ) from fun h => hn' (DFunLike.coe_injective h))
      refine ⟨op e u - τ e • u,?_,?_,?_⟩
      · rw [map_sub,map_smul,pe]
        exact sub_ne_zero.mpr (fun heq => he (smul_left_injective Ω hu heq))
      · rw [map_sub,map_smul,act,ha,smul_zero,smul_zero,sub_zero]
      · intro t ht
        rw [map_sub,map_smul,act]
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact sub_self _
        · rw [hs t ht,smul_zero,smul_zero,sub_zero]
  let _ := Fintype.ofFinite (E →ₐ[ℚ] Ω)
  obtain ⟨u,hu,ha,hs⟩ := kill (Finset.univ.erase a) (by simp)
  have hz : u = 0 := joint u fun t => by
    by_cases h : t = a
    · subst t; exact ha
    · exact hs _ (by simp [h])
  exact hu (hz ▸ map_zero p)


open Matrix
/-- Restrict a faithful action of the geometric endomorphism algebra to
    a subalgebra, then to one multiplicity space. The vectors in the
    isotypic blocks need only span. -/
theorem faithful_from_full {S : Type} [AddCommGroup S] [Module ℚ S]
    (u : R →ₗ[ℚ] S) (hu : Function.Injective u)
    (act : S →ₗ[ℚ] Module.End Ω V) (faithful : Function.Injective (act.liftBaseChange Ω))
    (f : (E →ₐ[ℚ] Ω) → (R →ₗ[ℚ] Matrix (Fin 2) (Fin 2) Ω))
    (wt : ∀ τ (e : E) (x : R), f τ (e • x) = τ e • f τ x)
    (b : (E →ₐ[ℚ] Ω) → Fin 2 → (Fin 2 → Ω) →ₗ[Ω] V)
    (span : Submodule.span Ω {v | ∃ τ i x, b τ i x = v} = ⊤)
    (comm : ∀ τ i x y, act (u x) (b τ i y) = b τ i (f τ x *ᵥ y))
    (r : R →ₗ[E] Matrix (Fin 2) (Fin 2) Ω)
    (hr : ∀ x, f (IsScalarTower.toAlgHom ℚ E Ω) x = r x) :
    Function.Injective (r.liftBaseChange Ω) := by
  apply single_faithful f wt _ r hr
  intro z hz
  have eq (τ : E →ₐ[ℚ] Ω) (i : Fin 2) (y : Fin 2 → Ω) (t : Ω ⊗[ℚ] R) :
      act.liftBaseChange Ω (u.lTensor Ω t) (b τ i y) =
      b τ i (((f τ).liftBaseChange Ω t) *ᵥ y) := by
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
      change a • act (u x) (b τ i y) = b τ i ((a • f τ x) *ᵥ y)
      rw [comm,smul_mulVec,map_smul]
    | add x y' hx hy =>
      rw [map_add,map_add,LinearMap.add_apply,hx,hy,map_add,add_mulVec,map_add]
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) u hu
  apply faithful
  rw [map_zero,map_zero]
  apply LinearMap.ext_on span
  rintro _ ⟨τ,i,y,rfl⟩
  rw [eq, hz, zero_mulVec, map_zero]
  rfl

end NumberFieldES.Block
#print axioms NumberFieldES.Block.single_faithful
#print axioms NumberFieldES.Block.faithful_from_full
