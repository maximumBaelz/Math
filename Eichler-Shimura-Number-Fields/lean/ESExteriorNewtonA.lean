import ESEulerOps

/-!
# Newton recurrence from multiplication and contraction

For an endomorphism B in degree one, take the sum of the traces of
L(B xᵢ) Dᵢ F in degree r. Cycling F and L through the trace switches to
degree r-1, where the contraction relation leaves a diagonal term and
the same trace sum with B replaced by F₁ B. The degree-zero contraction
is the zero endomorphism.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace NumberFieldES.Taylor.ExteriorOps
open LinearMap (trace)
variable {K : Type} [Field K] {n : ℕ} {H : ℕ → Type}
    [∀ r, AddCommGroup (H r)] [∀ r, Module K (H r)] [∀ r, FiniteDimensional K (H r)]
    {F : ∀ r, Module.End K (H r)} (A : ExteriorOps K n H F)

/-- Multiplication after contraction, extended by zero to degree zero. -/
def insertAfter : ∀ r, Fin n → H 1 → Module.End K (H r)
  | 0, _, _ => 0
  | r+1, i, x => (A.L r x).comp (A.D r i)

/-- The auxiliary trace sum Tᵣ(B). -/
def weightedTrace (r : ℕ) (B : Module.End K (H 1)) : K :=
  ∑ i, trace K (H r) ((A.insertAfter r i (B (A.b i))).comp (F r))

@[simp] theorem weightedTrace_zero (B : Module.End K (H 1)) :
    A.weightedTrace 0 B = 0 := by
  simp [weightedTrace, insertAfter]

private theorem remove_insert (r : ℕ) (i : Fin n) (x : H 1) :
    (A.D r i).comp (A.L r x) =
      A.b.repr x i • (LinearMap.id : Module.End K (H r)) - A.insertAfter r i x := by
  apply LinearMap.ext
  intro y
  cases r with
  | zero => simpa [insertAfter] using A.car0 i x y
  | succ r =>
    simpa [insertAfter] using eq_sub_of_add_eq (A.car r i x y)

private theorem trace_term (r : ℕ) (i : Fin n) (x : H 1) :
    trace K (H (r+1)) ((A.insertAfter (r+1) i x).comp (F (r+1))) =
      A.b.repr (F 1 x) i * trace K (H r) (F r) -
        trace K (H r) ((A.insertAfter r i (F 1 x)).comp (F r)) := by
  have naturality : (F (r+1)).comp (A.L r x) = (A.L r (F 1 x)).comp (F r) :=
    LinearMap.ext (fun y => A.natural r x y)
  rw [insertAfter, LinearMap.comp_assoc, LinearMap.trace_comp_cycle, naturality,
    ← LinearMap.comp_assoc, A.remove_insert, LinearMap.sub_comp, LinearMap.smul_comp,
    LinearMap.id_comp, map_sub, map_smul, smul_eq_mul]

/-- The recurrence before restricting B to powers of F₁. -/
theorem weightedTrace_step (r : ℕ) (B : Module.End K (H 1)) :
    A.weightedTrace (r+1) B = trace K (H 1) (F 1 * B) * trace K (H r) (F r) -
      A.weightedTrace r (F 1 * B) := by
  unfold weightedTrace
  simp_rw [A.trace_term]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, LinearMap.trace_eq_matrix_trace K A.b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply]

theorem weightedTrace_one (r : ℕ) :
    A.weightedTrace r 1 = (r : K) * trace K (H r) (F r) := by
  cases r with
  | zero => simp
  | succ r =>
    have he : (∑ i, ((A.L r (A.b i)).comp (A.D r i)).comp (F (r+1))) =
        ((r+1 : ℕ) : K) • F (r+1) := by
      apply LinearMap.ext
      intro y
      simpa only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply]
        using congrArg (fun f : Module.End K (H (r+1)) => f (F (r+1) y)) (A.euler r)
    simp only [weightedTrace, insertAfter, Module.End.one_apply]
    rw [← map_sum, he, map_smul, smul_eq_mul]

include A in
/-- T r i is Tᵣ(F₁^i). The recursion holds in all degrees, including
those above the dimension of the degree-one space. -/
theorem newton :
    ∃ T : ℕ → ℕ → K, (∀ i, T 0 i = 0) ∧
      (∀ r, T r 0 = (r : K) * trace K (H r) (F r)) ∧
      ∀ r i, T (r+1) i =
        trace K (H 1) ((F 1)^(i+1)) * trace K (H r) (F r) - T r (i+1) := by
  refine ⟨fun r i => A.weightedTrace r ((F 1)^i), ?_, ?_, ?_⟩
  · intro i
    exact A.weightedTrace_zero _
  · intro r
    simpa only [pow_zero] using A.weightedTrace_one r
  · intro r i
    simpa only [pow_succ'] using A.weightedTrace_step r ((F 1)^i)

end NumberFieldES.Taylor.ExteriorOps
#print axioms NumberFieldES.Taylor.ExteriorOps.weightedTrace_step
#print axioms NumberFieldES.Taylor.ExteriorOps.newton