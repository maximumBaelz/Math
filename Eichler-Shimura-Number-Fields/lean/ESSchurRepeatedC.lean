import Challenge
/-!
Schur's lemma for a direct sum of copies of a fixed irreducible constituent.
The action on the multiplicity space is obtained by proving every matrix
block of a commuting endomorphism is scalar.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open Matrix
open scoped Classical
namespace NumberFieldES
namespace Repeated
variable {G F D : Type} [Field F] [IsAlgClosed F] [Ring D] {n m : ℕ}
    (t : G → GL (Fin n) F) (ht : MainClauses.AbelianCuspForms.Irreducible t)

include ht in
theorem scalar [NeZero n] (u : Module.End F (Fin n → F))
    (h : ∀ σ x, u ((t σ).val *ᵥ x) = (t σ).val *ᵥ u x) :
    ∃ c : F, ∀ x, u x = c • x := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue u
  let V := Module.End.eigenspace u c
  have hs : MainClauses.AbelianCuspForms.Stable t V := by
    intro σ x hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [h, Module.End.mem_eigenspace_iff.mp hx, Matrix.mulVec_smul]
  have hv : V = ⊤ := (ht.2 V hs).resolve_left hc
  exact ⟨c,fun x => Module.End.mem_eigenspace_iff.mp (show x ∈ V by rw [hv]; trivial)⟩

def row (r : Fin m) : (Fin n → F) →ₗ[F] (Fin m → Fin n → F) :=
  LinearMap.single F (fun _ => Fin n → F) r

omit [IsAlgClosed F] in
theorem row_sum (x : Fin m → Fin n → F) : ∑ r, row r (x r) = x :=
  LinearMap.sum_single_apply (fun _ : Fin m => Fin n → F) x

omit [IsAlgClosed F] in
theorem row_action (σ : G) (r : Fin m) (x : Fin n → F) :
    row r ((t σ).val *ᵥ x) = fun i => (t σ).val *ᵥ row r x i := by
  funext i
  by_cases h : i = r <;> simp [row,h]

include ht in
theorem action [NeZero n] (a : D →+* Module.End F (Fin m → Fin n → F))
    (h : ∀ d σ x, a d (fun i => (t σ).val *ᵥ x i) = fun i => (t σ).val *ᵥ (a d x) i) :
    ∃ ρ : D →+* Matrix (Fin m) (Fin m) F,
      ∀ d x i j, a d x i j = ∑ r, ρ d i r * x r j := by
  have hb (d : D) (i r : Fin m) : ∃ c : F, ∀ x : Fin n → F, a d (row r x) i = c • x := by
    let u : Module.End F (Fin n → F) :=
      (LinearMap.proj i).comp ((a d).comp (row r))
    apply scalar t ht u
    intro σ x
    change a d (row r ((t σ).val *ᵥ x)) i = (t σ).val *ᵥ a d (row r x) i
    rw [row_action t, h]
  choose b hb using hb
  have hf (d : D) (x : Fin m → Fin n → F) (i : Fin m) (j : Fin n) :
      a d x i j = ∑ r, b d i r * x r j := by
    conv_lhs => rw [← row_sum x]
    simp only [map_sum, Finset.sum_apply, hb, Pi.smul_apply, smul_eq_mul]
  have get (d : D) (i r : Fin m) : a d (row r 1) i 0 = b d i r := by
    rw [hb]
    simp
  let ρ : D →+* Matrix (Fin m) (Fin m) F := {
    toFun := fun d => Matrix.of (b d)
    map_zero' := by
      ext i r
      change b 0 i r = 0
      rw [← get,map_zero]
      rfl
    map_one' := by
      ext i r
      change b 1 i r = (1 : Matrix (Fin m) (Fin m) F) i r
      rw [← get,map_one]
      by_cases he : i = r <;> simp [row,Matrix.one_apply,he]
    map_add' := by
      intro d e
      ext i r
      change b (d+e) i r = b d i r + b e i r
      rw [← get,← get,← get,map_add]
      rfl
    map_mul' := by
      intro d e
      ext i r
      rw [Matrix.of_apply, Matrix.mul_apply, ← get, map_mul, Module.End.mul_apply, hf]
      simp only [get, Matrix.of_apply] }
  exact ⟨ρ,hf⟩
end Repeated

theorem schur_repeated {k : Type} [Field k] [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]
    {D : Type} [DivisionRing D] (t : MainClauses.AbelianCuspForms.Rep k ℓ 2)
    (ht : MainClauses.AbelianCuspForms.Irreducible t)
    (a : D →+* Module.End (PadicAlgCl ℓ) (Fin 2 → Fin 2 → PadicAlgCl ℓ))
    (h : ∀ d σ x, a d (fun i => (t σ).val *ᵥ x i) = fun i => (t σ).val *ᵥ (a d x) i) :
    ∃ ρ : D →+* Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ),
      ∀ d x i j, a d x i j = ∑ r, ρ d i r * x r j :=
  Repeated.action t ht a h
end NumberFieldES
#print axioms NumberFieldES.schur_repeated