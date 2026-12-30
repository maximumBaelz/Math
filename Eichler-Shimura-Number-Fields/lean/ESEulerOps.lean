import ESExteriorOps
/-!
# Degree-one generators and the Euler operator

A contraction sends every degree-one multiple with a different index
back into the image of that index. Inducting over a subfamily therefore
turns the upper degree bound into a spanning theorem. No anticommutation
of the contractions themselves is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace NumberFieldES.Taylor.ExteriorOps
variable {K : Type} [Field K] {n : ℕ}
    {H : ℕ → Type} [∀ r, AddCommGroup (H r)] [∀ r, Module K (H r)]
    [∀ r, FiniteDimensional K (H r)] {F : ∀ r, Module.End K (H r)}
    (A : ExteriorOps K n H F)

theorem generate_subfamily (S : Finset (Fin n)) (r : ℕ) (h : n < r+1+S.card)
    (V : Submodule K (H (r+1)))
    (hV : ∀ i ∈ S, ∀ y, A.L r (A.b i) y ∈ V) (x : H (r+1)) : x ∈ V := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    have := A.above (r+1) (by simpa using h)
    rw [Subsingleton.elim x 0]
    exact V.zero_mem
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h
    have hcar := A.car r i (A.b i) x
    simp only [Module.Basis.repr_self,Finsupp.single_eq_same,one_smul] at hcar
    rw [← hcar]
    refine V.add_mem ?_ (hV i (Finset.mem_insert_self ..) _)
    apply ih (r+1) (by omega) (V.comap (A.D (r+1) i)) _ (A.L (r+1) (A.b i) x)
    intro j hj y
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    have he := A.car r i (A.b j) y
    simp [hne.symm] at he
    rw [Submodule.mem_comap, eq_neg_of_add_eq_zero_left he]
    exact V.neg_mem (hV j (Finset.mem_insert_of_mem hj) _)

theorem generate (r : ℕ) (V : Submodule K (H (r+1)))
    (hV : ∀ i, ∀ y, A.L r (A.b i) y ∈ V) (x : H (r+1)) : x ∈ V :=
  A.generate_subfamily Finset.univ r (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    V (fun i _ => hV i) x

private theorem euler_apply (r : ℕ) (x : H (r+1)) :
    ∑ i, A.L r (A.b i) (A.D r i x) = ((r+1 : ℕ) : K) • x := by
  induction r with
  | zero =>
    let E := (∑ i, (A.L 0 (A.b i)).comp (A.D 0 i)) - LinearMap.id
    have h : x ∈ LinearMap.ker E := by
      apply A.generate
      intro j y
      rw [LinearMap.mem_ker]
      simp [E,LinearMap.sum_apply,A.car0,Finsupp.single_apply,apply_ite]
    rw [LinearMap.mem_ker] at h
    simpa [E,LinearMap.sum_apply] using sub_eq_zero.mp h
  | succ r ih =>
    let E := (∑ i, (A.L (r+1) (A.b i)).comp (A.D (r+1) i)) -
      ((r+1+1 : ℕ) : K) • LinearMap.id
    have h : x ∈ LinearMap.ker E := by
      apply A.generate
      intro j y
      rw [LinearMap.mem_ker]
      simp only [E,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,
        LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
      have he (i : Fin n) := eq_sub_of_add_eq (A.car r i (A.b j) y)
      simp only [he,map_sub,map_smul,A.anti r _ (A.b j),sub_neg_eq_add]
      rw [Finset.sum_add_distrib,←map_sum,ih,map_smul]
      simp [Finsupp.single_apply,add_smul,add_comm]
    rw [LinearMap.mem_ker] at h
    simpa only [E,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero] using h

theorem euler (r : ℕ) :
    (∑ i, (A.L r (A.b i)).comp (A.D r i)) = ((r+1 : ℕ) : K) • LinearMap.id := by
  ext x
  simpa only [LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    LinearMap.id_apply] using A.euler_apply r x

end NumberFieldES.Taylor.ExteriorOps
#print axioms NumberFieldES.Taylor.ExteriorOps.euler

