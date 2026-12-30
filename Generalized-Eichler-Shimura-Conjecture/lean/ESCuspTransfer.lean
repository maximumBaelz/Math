import ESCuspBar
/-!
# End action on the truncated bar complex

The determinant argument uses the radical ratio and the top-degree
identity. The chain action also includes every lower-degree character.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
open NumberField
open MainClauses.AbelianCuspForms hiding Rep
open MainClauses.ArithmeticGeometry.AbelianModularity
open CharactersWithLocalConditions (Fld)
open scoped Classical
namespace NumberFieldES.Taylor.Ends
variable {k : Fld} [NumberField k]

variable (U : Subgroup (𝓞 k)ˣ)

def dilate (a : k) : Module.End ℂ (fixed U) where
  toFun z := ⟨z.val.compLinearMap (Algebra.lmul ℚ k a), by
    intro u x
    change z.val (fun i => a * ((u.val : k) * x i)) = z.val (fun i => a * x i)
    simp_rw [mul_left_comm a (u.val : k)]
    exact z.property u (fun i => a * x i)⟩
  map_add' z y := by apply Subtype.ext; rfl
  map_smul' c z := by apply Subtype.ext; rfl

def productWeight (a : k) (S : Finset (k →+* ℂ)) := ∏ σ ∈ S, σ a

def pullHigh (a : k) : Module.End ℂ (High U) where
  toFun z j S := productWeight a S.val • z j S
  map_add' z y := by funext j S; exact smul_add _ _ _
  map_smul' c z := by funext j S; exact smul_comm (productWeight a S.val) c (z j S)

def pullLower (a : k) : Module.End ℂ (Lower U) where
  toFun z j S := productWeight a S.val • z j S
  map_add' z y := by funext j S; exact smul_add _ _ _
  map_smul' c z := by funext j S; exact smul_comm (productWeight a S.val) c (z j S)

def pullClosed (a : k) : Module.End ℂ (Closed U) :=
  (dilate U a).prodMap (pullHigh U a)

theorem pull_chain (a : k) (z : Lower U) :
    pullClosed U a (coboundary U z) = coboundary U (pullLower U a z) := by
  apply Prod.ext
  · exact map_zero (dilate U a)
  · funext j S
    exact (map_smul (groupCohomology.toCocycles (weightRep U S.val) j.val (j.val+1)).hom
      (productWeight a S.val) (z j S)).symm

variable {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

def ratio (M : Mat (𝓞 k)) : k := (M 1 1 : k) / (M 0 0 : k)

omit [NumberField ↥k] in
theorem radical (hw : RayGenerator p w) (l : Residue p → 𝓞 k)
    (i : Option (Residue p)) (x : k) :
    ratio (branch w l i) * x = conjugateRadical (branch w l i) x := by
  have h : ((1 : 𝓞 k) : k) ≠ 0 := one_ne_zero
  cases i with
  | none => exact (conjugate_triangular 1 w 0 x h hw.nonzero).symm
  | some i => exact (conjugate_triangular w 1 (l i) x hw.nonzero h).symm

def transfer (w : 𝓞 k) (l : Residue p → 𝓞 k) : Module.End ℂ (Closed U) :=
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  ∑ i, pullClosed U (ratio (branch w l i))

def atVec (v : Fin (Module.finrank ℚ k) → k) : TopForm k →ₗ[ℂ] ℂ where
  toFun z := z v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_sum {I : Type} [Fintype I] (s : I → TopForm k) (v : Fin (Module.finrank ℚ k) → k) :
    (∑ i, s i) v = ∑ i, s i v := map_sum (atVec v) s Finset.univ

theorem transfer_top (hw : RayGenerator p w) (l : Residue p → 𝓞 k) (z : Closed U) :
    top U (transfer U w l z) = (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • top U z := by
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  rw [transfer, LinearMap.sum_apply, map_sum]
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  rw [Submodule.coe_sum, eval_sum]
  change (∑ i : Option (Residue p),
    z.1.val (fun j => ratio (branch w l i) * v j)) = (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) * z.1.val v
  simp_rw [radical hw]
  exact hw.top_trace l _ v

end NumberFieldES.Taylor.Ends
#print axioms NumberFieldES.Taylor.Ends.transfer_top
#print axioms NumberFieldES.Taylor.Ends.pull_chain