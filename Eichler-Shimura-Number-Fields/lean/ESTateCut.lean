import ESTateSplitB
/-! A nontrivial unipotent in the two-dimensional constituent gives
a proper fixed subspace on each of its two copies. The fixed subspace
and the simultaneous central eigenspace are both defined over L. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix Module
open scoped Classical TensorProduct
namespace NumberFieldES.TateAction

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    {n : ℕ} {S : Type}

def cut (a : S → Matrix (Fin n) (Fin n) L) (c : S → L)
    (H : Matrix (Fin n) (Fin n) L) : Submodule L (Fin n → L) where
  carrier := {x | H *ᵥ x = x ∧ ∀ s, a s *ᵥ x = c s • x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [mulVec_add, hx.1, hy.1], fun s =>
      by rw [mulVec_add, hx.2, hy.2, smul_add]⟩
  smul_mem' := by
    intro k x hx
    exact ⟨by rw [mulVec_smul, hx.1], fun s =>
      by rw [mulVec_smul, hx.2, smul_comm]⟩

private theorem project_eq (M : Matrix (Fin n) (Fin n) L) (x : Fin n → Ω)
    (u : Ω →ₗ[L] L) :
    M *ᵥ (u ∘ x) = u ∘ (M.map (algebraMap L Ω) *ᵥ x) := by
  funext i
  simp only [mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => (u.map_smul (M i j) (x j)).symm.trans
    (congrArg u (Algebra.smul_def _ _))

theorem cut_nontrivial (a : S → Matrix (Fin n) (Fin n) L) (c : S → L)
    (H : Matrix (Fin n) (Fin n) L) (x : Fin n → Ω) (hx : x ≠ 0)
    (hh : H.map (algebraMap L Ω) *ᵥ x = x)
    (ha : ∀ s, (a s).map (algebraMap L Ω) *ᵥ x = (algebraMap L Ω (c s)) • x) :
    Nontrivial (cut a c H) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (fun e => hx (funext e))
  obtain ⟨u, hu⟩ := Module.Projective.exists_dual_eq_one L hi
  have hm : u ∘ x ∈ cut a c H := by
    refine ⟨by rw [project_eq, hh], ?_⟩
    intro s
    rw [project_eq, ha]
    funext j
    change u (algebraMap L Ω (c s) * x j) = _
    rw [← Algebra.smul_def, map_smul]
    rfl
  refine ⟨⟨⟨_,hm⟩, 0, fun he => (one_ne_zero : (1:L) ≠ 0) ?_⟩⟩
  exact hu.symm.trans (congrFun (congrArg Subtype.val he) i)

private theorem cut_le (a : S → Matrix (Fin n) (Fin n) L) (c : S → L)
    (H : Matrix (Fin n) (Fin n) L) (B : Submodule Ω (Fin n → Ω))
    (hb : ∀ x ∈ cut a c H, algebraMap L Ω ∘ x ∈ B) :
    finrank L (cut a c H) ≤ finrank Ω B := by
  let V := cut a c H
  let b := Module.finBasis L V
  let u : Fin (finrank L V) → B := fun i => ⟨_, hb _ (b i).property⟩
  have hi : LinearIndependent L (fun i => (b i).val) :=
    b.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have ho : LinearIndependent Ω u := by
    apply LinearIndependent.of_comp B.subtype
    exact linearIndependent_algebraMap_comp_iff.mpr hi
  simpa using ho.fintype_card_le_finrank

theorem cut_bound (a : S → Matrix (Fin n) (Fin n) L) (c : S → L)
    (H : Matrix (Fin n) (Fin n) L) (t : Matrix (Fin 2) (Fin 2) Ω)
    (j : (Fin 2 → Fin 2 → Ω) →ₗ[Ω] (Fin n → Ω))
    (hj : Function.Injective j)
    (he : ∀ x, j (fun i => t *ᵥ x i) = H.map (algebraMap L Ω) *ᵥ j x)
    (hc : ∀ x, x ∈ Set.range j ↔ ∀ s, (a s).map (algebraMap L Ω) *ᵥ x =
      algebraMap L Ω (c s) • x)
    (ht : t ≠ 1) : finrank L (cut a c H) ≤ 2 := by
  let V := Module.End.eigenspace t.mulVecLin (1 : Ω)
  have hne : V ≠ ⊤ := by
    intro heq
    apply ht
    apply Matrix.mulVec_injective
    funext x
    have h1 : x ∈ V := by rw [heq]; exact Submodule.mem_top
    simpa [V, Module.End.mem_eigenspace_iff] using h1
  have hd : finrank Ω V < 2 := by simpa using Submodule.finrank_lt hne
  let e : (Fin 2 → V) →ₗ[Ω] (Fin 2 → Fin 2 → Ω) :=
    { toFun := fun f i => (f i).val, map_add' := by intros; rfl,
      map_smul' := by intros; rfl }
  refine (cut_le a c H (j.comp e).range ?_).trans ((j.comp e).finrank_range_le.trans ?_)
  · intro x hx
    have hmem : algebraMap L Ω ∘ x ∈ Set.range j := by
      apply (hc _).mpr
      intro s
      funext i
      rw [← RingHom.map_mulVec, hx.2, Pi.smul_apply, smul_eq_mul, map_mul]
      rfl
    obtain ⟨y, hy⟩ := hmem
    have hfix : (fun i => t *ᵥ y i) = y := by
      apply hj
      rw [he, hy]
      funext i
      rw [← RingHom.map_mulVec, hx.1]
      rfl
    have hyV (i : Fin 2) : y i ∈ V := by
      rw [show V = Module.End.eigenspace t.mulVecLin (1 : Ω) from rfl,
        Module.End.mem_eigenspace_iff, one_smul]
      exact congrFun hfix i
    exact ⟨fun i => ⟨_, hyV i⟩, hy⟩
  · rw [Module.finrank_pi_fintype]
    simp
    omega
end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.cut_bound
#print axioms NumberFieldES.TateAction.cut_nontrivial
