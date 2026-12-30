import ESDeRhamAction
import ESOrbitTrace
/-! Filtration zero after finite base change, by weighted Galois averaging. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module Matrix PadicHodge TensorProduct
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent
variable {p n : ℕ} [Fact p.Prime]
    {K L : PadicCoeffField p} {ρ : LRep p n}

/-- No normality assumption is required on the finite extension. -/
theorem filtration_baseChange (hr : IsRep K ρ) (hl : K ≤ L)
    (hfin : FiniteDimensional ℚ_[p] L)
    (h : FontaineDdR K ρ ≤ DeRhamFiltrationTensor p (Qp p) n 0) :
    FontaineDdR L ρ ≤ DeRhamFiltrationTensor p (Qp p) n 0 := by
  intro d hd
  have fix (s : Γ p) (hs : s ∈ L.fixingSubgroup) : Dact ρ s d = d := by
    simp only [FontaineDdR,D,Submodule.mem_iInf] at hd
    exact hd s hs
  let H := K.fixingSubgroup
  let u : H → (L →ₐ[ℚ_[p]] Qp p) := fun g => g.val.toAlgHom.comp L.val
  let A := Set.range u
  let r : A → H := fun i => i.property.choose
  have hr' (i : A) : u (r i) = i.val := i.property.choose_spec
  let e (i : A) : L →+* Qp p := i.val.toRingHom
  have he : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (AlgHom.ext fun x => DFunLike.congr_fun hij x)
  have hres (i : A) (x : L) : (r i).val x = e i x := DFunLike.congr_fun (hr' i) x
  let j (g : H) (i : A) : A := ⟨u (g*r i), _, rfl⟩
  have hj (g : H) (i : A) (x : L) : e (j g i) x = g.val (e i x) := by
    rw [← hres i]
    rfl
  have hbij (g : H) : Function.Bijective (j g) := by
    apply (Finite.injective_iff_bijective).mp
    intro i k hik
    apply he
    ext x
    apply g.val.injective
    rw [←hj,←hj,hik]
  let w (i : A) := Dact ρ (r i).val d
  have hw (g : H) (i : A) : Dact ρ g.val (w i) = w (j g i) := by
    let s := (r (j g i))⁻¹ * (g*r i)
    have hs : s.val ∈ L.fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      intro x hx
      have he' := hj g i ⟨x,hx⟩
      rw [← hres,← hres] at he'
      change (r (j g i)).val.symm (g.val ((r i).val x)) = x
      exact (r (j g i)).val.symm_apply_eq.mpr he'.symm
    have hh : g.val * (r i).val = (r (j g i)).val * s.val := by
      change (g*r i : H).val = (r (j g i) * s : H).val
      unfold s
      rw [mul_inv_cancel_left]
    unfold w
    rw [←Dact_mul hr g.property (r i).property,hh,
      Dact_mul hr (r _).property s.property,fix _ hs]
  let i₀ : A := ⟨u 1,_,rfl⟩
  have hw₀ : w i₀ = d := by
    apply fix
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    exact hres i₀ ⟨x,hx⟩
  let : Fintype A := Fintype.ofFinite _
  let T := DeRhamFiltrationTensor p (Qp p) n 0
  have ht (a : L) : (∑ i : A, barr p (e i a) • w i) ∈ T := by
    apply h
    simp only [FontaineDdR,D,Submodule.mem_iInf]
    intro t ht
    let g : H := ⟨t,ht⟩
    change Dact ρ g.val _ = _
    rw [map_sum]
    apply Fintype.sum_bijective (j g) (hbij g)
    intro i
    rw [Dact_smul,hw,hj]
  rw [← hw₀]
  apply separate_sum (barr p) T.toAddSubgroup Fstable e he i₀
    (Finset.univ.erase i₀) (Finset.notMem_erase _ _) _ w
  intro a
  have hh := ht a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hh
  exact hh

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.filtration_baseChange
