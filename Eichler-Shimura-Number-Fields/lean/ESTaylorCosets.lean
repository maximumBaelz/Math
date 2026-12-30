import ESTaylorFinal

/-!
# Right cosets and the action on the exterior power for a ray prime

For a positive generator w equal to one modulo N, the matrices of
determinant w are partitioned over the ring of integers itself. Reduction
of the image line gives the index. The upper triangular representatives
can be made congruent to 1 at the level and at any auxiliary denominator
in the upper right entry. Their action is computed by conjugation on the
additive radical and pullback of arbitrary complex-valued top forms.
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

section MatrixBranches
variable {R F : Type} [CommRing R] [IsDomain R] [Field F]
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- An integral matrix and its two columns reduced to the residue field.
The finite chart describes the line (t,1), infinity the line (1,0). -/
def Line (f : R →+* F) (M : Mat R) : Option F → Prop
  | none => f (M 1 0) = 0 ∧ f (M 1 1) = 0
  | some t => f (M 0 0) = t * f (M 1 0) ∧ f (M 0 1) = t * f (M 1 1)

def branch (w : R) (l : F → R) : Option F → Mat R
  | none => !![1, 0; 0, w]
  | some t => !![w, l t; 0, 1]

omit [IsDomain R] [Field F] in
theorem det_branch (w : R) (l : F → R) (i : Option F) :
    (branch w l i).det = w := by
  cases i <;> simp [branch, Matrix.det_fin_two]

theorem unique_line (f : R →+* F) (w : R) (hw : w ≠ 0)
    (ker : ∀ x : R, f x = 0 ↔ w ∣ x) (M : Mat R) (hM : M.det = w) :
    ∃! i, Line f M i := by
  have hf := (ker w).mpr dvd_rfl
  rw [Matrix.det_fin_two] at hM
  have hdet := congrArg f hM
  rw [map_sub, map_mul, map_mul, hf, sub_eq_zero] at hdet
  by_cases h : f (M 1 0) = 0 ∧ f (M 1 1) = 0
  · refine ⟨none,h,?_⟩
    rintro (_|t) ht
    · rfl
    simp only [Line, h.1, h.2, mul_zero] at ht
    obtain ⟨c,hc⟩ := (ker _).mp h.1
    obtain ⟨d,hd⟩ := (ker _).mp h.2
    have hu : M 0 0 * d - M 0 1 * c = 1 := by
      apply mul_left_cancel₀ hw
      rw [mul_one]
      calc
        _ = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by rw [hc,hd]; ring
        _ = w := hM
    have hz := congrArg f hu
    simp [ht.1, ht.2] at hz
  · have ex : ∃ t, f (M 0 0) = t * f (M 1 0) ∧ f (M 0 1) = t * f (M 1 1) := by
      by_cases hc : f (M 1 0) = 0
      · have hd : f (M 1 1) ≠ 0 := fun hd => h ⟨hc,hd⟩
        rw [hc, mul_zero] at hdet
        exact ⟨_, by rw [hc,mul_zero]; exact (mul_eq_zero.mp hdet).resolve_right hd,
          (div_mul_cancel₀ _ hd).symm⟩
      · exact ⟨_, (div_mul_cancel₀ _ hc).symm, by
          rw [div_mul_eq_mul_div, eq_div_iff hc]
          exact hdet.symm⟩
    obtain ⟨u,hu,hv⟩ := ex
    refine ⟨some u,⟨hu,hv⟩,?_⟩
    rintro (_|t) ht
    · exact (h ht).elim
    simp only [Line] at ht
    congr 1
    by_cases hc : f (M 1 0) = 0
    · exact mul_right_cancel₀ (fun hd => h ⟨hc,hd⟩) (ht.2.symm.trans hv)
    · exact mul_right_cancel₀ hc (ht.1.symm.trans hu)

/-- Right-coset membership over the ring itself, including the determinant
condition on the change of basis. -/
theorem line_iff_factor (f : R →+* F) (w : R) (hw : w ≠ 0)
    (ker : ∀ x : R, f x = 0 ↔ w ∣ x) (l : F → R) (hl : ∀ t, f (l t) = t)
    (M : Mat R) (hM : M.det = w) (i : Option F) :
    Line f M i ↔ ∃ B : Mat R, B.det = 1 ∧ M = branch w l i * B := by
  have hf := (ker w).mpr dvd_rfl
  constructor
  · intro h
    suffices ∃ B, M = branch w l i * B by
      obtain ⟨B,hB⟩ := this
      rw [hB, Matrix.det_mul, det_branch] at hM
      exact ⟨B,mul_left_cancel₀ hw (hM.trans (mul_one w).symm),hB⟩
    cases i with
    | none =>
      simp only [Line] at h
      obtain ⟨c,hc⟩ := (ker _).mp h.1
      obtain ⟨d,hd⟩ := (ker _).mp h.2
      refine ⟨!![M 0 0,M 0 1;c,d],?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [branch, hc, hd]
    | some t =>
      simp only [Line] at h
      have hdiv (j : Fin 2) (hj : f (M 0 j) = t * f (M 1 j)) :
          w ∣ M 0 j - l t * M 1 j := by
        rw [← ker, map_sub, map_mul, hl, hj, sub_self]
      obtain ⟨a,ha⟩ := hdiv 0 h.1
      obtain ⟨b,hb⟩ := hdiv 1 h.2
      refine ⟨!![a,b; M 1 0,M 1 1],?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [branch, sub_eq_iff_eq_add.mp ha, sub_eq_iff_eq_add.mp hb]
  · rintro ⟨B,_,rfl⟩
    cases i <;> simp [Line, branch, Matrix.mul_apply, Fin.sum_univ_two, hf, hl]

end MatrixBranches

section Ray
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

abbrev Residue {N : Ideal (𝓞 k)} (p : Good N) := 𝓞 k ⧸ p.val.asIdeal

/-- The lift can be taken divisible by any auxiliary denominator supported
away from p, as well as congruent to zero at level N. -/
theorem RayGenerator.lifts (hw : RayGenerator p w)
    (e : 𝓞 k) (he : e ∉ p.val.asIdeal) :
    ∃ l : Residue p → 𝓞 k, (∀ t, Ideal.Quotient.mk p.val.asIdeal (l t) = t) ∧
      (∀ t, l t ∈ N) ∧ (∀ t, e ∣ l t) := by
  let _ := Ideal.Quotient.field p.val.asIdeal
  let f := Ideal.Quotient.mk p.val.asIdeal
  have hn : f e ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp he
  have hz : f w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [hw.generates]; exact Ideal.mem_span_singleton_self _)
  have hs (t : Residue p) : ∃ a, f a = t / f e := Ideal.Quotient.mk_surjective _
  choose a ha using hs
  refine ⟨fun t => (1 - w) * (a t * e),?_,?_,?_⟩
  · intro t
    change f _ = _
    rw [map_mul, map_sub, map_one, hz, sub_zero, one_mul, map_mul, ha, div_mul_cancel₀ _ hn]
  · intro t
    exact Ideal.mul_mem_right _ _ (by simpa using N.neg_mem hw.congruent)
  · intro t
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem RayGenerator.right_cosets (hw : RayGenerator p w)
    (l : Residue p → 𝓞 k) (hl : ∀ t, Ideal.Quotient.mk p.val.asIdeal (l t) = t)
    (M : Mat (𝓞 k)) (hM : M.det = w) :
    ∃! i, ∃ B : Mat (𝓞 k), B.det = 1 ∧ M = branch w l i * B := by
  let _ := Ideal.Quotient.field p.val.asIdeal
  let f := Ideal.Quotient.mk p.val.asIdeal
  have hn : w ≠ 0 := fun hw0 => hw.nonzero (by rw [hw0]; rfl)
  have ker (x) : f x = 0 ↔ w ∣ x := by
    change Ideal.Quotient.mk p.val.asIdeal x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, hw.generates, Ideal.mem_span_singleton]
  simp_rw [← line_iff_factor f w hn ker l hl M hM]
  exact unique_line f w hn ker M hM

omit [NumberField ↥k] in
theorem RayGenerator.level_branch (hw : RayGenerator p w)
    (l : Residue p → 𝓞 k) (hl : ∀ t, l t ∈ N) (i : Option (Residue p)) :
    (branch w l i).map (Ideal.Quotient.mk N) = 1 := by
  have h1 : Ideal.Quotient.mk N w = 1 := by
    rw [← map_one (Ideal.Quotient.mk N), Ideal.Quotient.eq]
    exact hw.congruent
  have h0 (t) : Ideal.Quotient.mk N (l t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hl _)
  ext a b
  cases i <;> fin_cases a <;> fin_cases b <;> simp [branch, h1, h0]
end Ray

section Exterior
variable {k : Fld} [NumberField k]
abbrev TopForm (k : Fld) [NumberField k] := k [⋀^Fin (Module.finrank ℚ k)]→ₗ[ℚ] ℂ

/-- The scalar on a complex-valued maximal alternating form on the
rational additive radical, without an orientation choice. -/
theorem top_pullback (a : TopForm k) (u : k) (x : Fin (Module.finrank ℚ k) → k) :
    a (fun i => u * x i) = (Algebra.norm ℚ u : ℂ) * a x := by
  let e := Module.finBasis ℚ k
  let g : ℚ →ₗ[ℚ] ℂ := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (a e)
  have hg : a = g.compAlternatingMap e.det := by
    refine Module.Basis.ext_alternating e ?_
    intro i hi
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change a (e ∘ σ) = (g.compAlternatingMap e.det) (e ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [g, e.det_self]
  rw [hg, LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply]
  change g (e.det ((Algebra.lmul ℚ k u) ∘ x)) = (Algebra.norm ℚ u : ℂ) * g (e.det x)
  rw [e.det_comp, ← Algebra.norm_apply, ← smul_eq_mul, map_smul, Rat.smul_def]

end Exterior

section BranchTrace
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

/-- A set of upper triangular representatives. The last clause requires
the right-coset property over the ring, not only a count of the branches. -/
structure Chart {N : Ideal (𝓞 k)} (p : Good N) (w e : 𝓞 k)
    (M : Option (Residue p) → Mat (𝓞 k)) : Prop where
  det : ∀ i, (M i).det = w
  triangular : ∀ i, M i 1 0 = 0
  level : ∀ i, (M i).map (Ideal.Quotient.mk N) = 1
  auxiliary : ∀ i, e ∣ M i 0 1
  complete : ∀ A : Mat (𝓞 k), A.det = w →
    ∃! i, ∃ B : Mat (𝓞 k), B.det = 1 ∧ A = M i * B

theorem RayGenerator.chart (hw : RayGenerator p w)
    (e : 𝓞 k) (he : e ∉ p.val.asIdeal) :
    ∃ l : Residue p → 𝓞 k, Chart p w e (branch w l) := by
  obtain ⟨l,hl,hn,hd⟩ := hw.lifts e he
  refine ⟨l,det_branch _ _,?_,hw.level_branch _ hn,?_,hw.right_cosets _ hl⟩
  · intro i; cases i <;> rfl
  · rintro (_|t)
    · exact dvd_zero _
    · exact hd t

def conjugateRadical (M : Mat (𝓞 k)) (x : k) : k :=
  let A := M.map (fun z : 𝓞 k => (z : k))
  (A⁻¹ * (!![1, x; 0, 1] * A)) 0 1

omit [NumberField ↥k] in
theorem conjugate_triangular (a b z : 𝓞 k) (x : k) (ha : (a : k) ≠ 0) (hb : (b : k) ≠ 0) :
    conjugateRadical !![a,z;0,b] x = ((b : k) / (a : k)) * x := by
  have hu : IsUnit (!![(a : k), (z : k); 0,(b : k)] : Mat k).det := by
    simp [Matrix.det_fin_two, mul_ne_zero ha hb]
  change ((!![(a : k), (z : k); 0,(b : k)] : Mat k)⁻¹ *
    (!![1,x;0,1] * !![(a : k), (z : k); 0,(b : k)])) 0 1 = _
  rw [triangular_correction _ _ _ _ ha, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rfl

/-- The sum on the top exterior power is computed for every alternating
form, with orientations and inverse conjugations included. -/
theorem RayGenerator.top_trace (hw : RayGenerator p w) (l : Residue p → 𝓞 k)
    (a : TopForm k) (x : Fin (Module.finrank ℚ k) → k) :
    let _ : Fintype (Residue p) := Fintype.ofFinite _
    ∑ i : Option (Residue p), a (fun j => conjugateRadical (branch w l i) (x j)) =
      (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) * a x := by
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  have hc1 : ((1 : 𝓞 k) : k) = 1 := rfl
  have h1 : ((1 : 𝓞 k) : k) ≠ 0 := one_ne_zero
  have hc : Fintype.card (Residue p) = Ideal.absNorm p.val.asIdeal :=
    Nat.card_eq_fintype_card.symm
  have ht := branchTrace_eq w (norm_pos_of_totally_positive hw.nonzero hw.positive)
    _ (congrArg Ideal.absNorm hw.generates)
  dsimp only
  rw [Fintype.sum_option, ← ht]
  simp only [branch, conjugate_triangular _ _ _ _ h1 hw.nonzero,
    conjugate_triangular _ _ _ _ hw.nonzero h1, top_pullback, hc1,
    div_one, one_div, branchTrace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hc, nsmul_eq_mul]
  ring

end BranchTrace
end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.RayGenerator.chart
#print axioms NumberFieldES.Taylor.RayGenerator.top_trace

