import QBlock02
/-! Packaging the symbol algebra as a Mathlib central simple algebra. -/
set_option autoImplicit false
open QuaternionAlgebra
noncomputable section
namespace NumberFieldES.Block
variable {E : Type*} [Field E] [CharZero E] {a b : E}

theorem quaternion_simple (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSimpleRing (QuaternionAlgebra E a 0 b) := by
  apply isSimpleRing_iff_isTwoSided_imp.mpr
  refine ⟨inferInstance, ?_⟩
  intro I hI
  by_cases ht : I = ⊤
  · exact .inr ht
  left
  let Q := QuaternionAlgebra E a 0 b
  letI : Nontrivial (Q ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr ht
  let f := Ideal.Quotient.mkₐ E I
  have h : Function.Injective f := by
    let q := QuaternionAlgebra.lift.symm f
    have he : q.liftHom = f := QuaternionAlgebra.lift.apply_symm_apply f
    rw [← he]
    exact faithful_quaternion q ha hb
  apply le_bot_iff.mp
  intro x hx
  change x = 0
  apply h
  rw [map_zero]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx

theorem quaternion_central (ha : a ≠ 0) (b : E) :
    Algebra.IsCentral E (QuaternionAlgebra E a 0 b) := by
  constructor
  intro x hx
  let i : QuaternionAlgebra E a 0 b := ⟨0,1,0,0⟩
  let j : QuaternionAlgebra E a 0 b := ⟨0,0,1,0⟩
  have h := Subalgebra.mem_center_iff.mp hx
  have h1 := congrArg QuaternionAlgebra.imK (h j)
  have h2 := congrArg QuaternionAlgebra.imK (h i)
  have h3 := congrArg QuaternionAlgebra.imJ (h i)
  simp [i,j] at h1 h2 h3
  have hx1 : x.imI = 0 := by linear_combination -h1 / 2
  have hx2 : x.imJ = 0 := by linear_combination h2 / 2
  have hx3 : x.imK = 0 := by
    apply (mul_eq_zero.mp (show a * x.imK = 0 from by linear_combination h3 / 2)).resolve_left ha
  exact Algebra.mem_bot.mpr ⟨x.re, by ext <;> simp [QuaternionAlgebra.algebraMap_eq, hx1,hx2,hx3]⟩

def symbolCSA (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) : CSA E where
  toAlgCat := AlgCat.of E (QuaternionAlgebra E a 0 b)
  isCentral := quaternion_central ha b
  isSimple := quaternion_simple ha hb
  fin_dim := by change Module.Finite E (QuaternionAlgebra E a 0 b); infer_instance

theorem symbol_rank (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    Module.finrank E (symbolCSA a b ha hb) = 4 :=
  QuaternionAlgebra.finrank_eq_four a 0 b

end NumberFieldES.Block
