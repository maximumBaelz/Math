import Challenge
/-! Frobenius and period scalar action. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module Matrix TensorProduct PadicHodge
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical TensorProduct
namespace NumberFieldES.PhiDescent
variable {p n : ℕ} [Fact p.Prime]
    {K L : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)}
    {τ : Γ p}

abbrev Period (p n : ℕ) [Fact p.Prime] := Fin n → Qp p ⊗[ℤ_[p]] Bst p
abbrev F (p n : ℕ) [Fact p.Prime] : Module.End (Qp p) (Period p n) :=
  semistableFrobenius p (Qp p) n
abbrev M (p n : ℕ) [Fact p.Prime] : Module.End (Qp p) (Period p n) :=
  mono p (Qp p) n

def scalar (n : ℕ) (c : Bst p) : Module.End (Qp p) (Period p n) :=
  { toFun := (((1 : Qp p) ⊗ₜ[ℤ_[p]] c) • ·)
    map_add' := fun x y => by
      funext i
      exact mul_add ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) (x i) (y i)
    map_smul' := fun a x => by
      funext i
      exact mul_smul_comm a ((1 : Qp p) ⊗ₜ[ℤ_[p]] c) (x i) }

lemma phi_mul (c : Bst p) (x : Period p n) :
    F p n (scalar n c x) = scalar n (φS c) (F p n x) := by
  funext i
  change φS.toLinearMap.baseChange (Qp p) (((1 : Qp p) ⊗ₜ[ℤ_[p]] c) * x i) =
    ((1 : Qp p) ⊗ₜ[ℤ_[p]] φS c) * (φS.toLinearMap.baseChange (Qp p) (x i))
  generalize x i = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul]
    simp only [AlgHom.toLinearMap_apply, map_mul]

lemma phi_mul_pow (c : Bst p) (x : Period p n) (i : ℕ) :
    (F p n ^ i) (scalar n c x) = scalar n (φS^[i] c) ((F p n ^ i) x) := by
  induction i with
  | zero => simp
  | succ i hi => rw [pow_succ', Module.End.mul_apply, hi, phi_mul, Function.iterate_succ_apply',
      Module.End.mul_apply]

lemma part_scalar {d : Period p n} (hd : d ∈ stPart L ρ τ)
    (a : Qp p) (ha : a ∈ L) (c : Bst p)
    (hc : semistableRingToDeRhamRing p c = W.fZ p a) :
    scalar n c d = τ a • d := by
  have hspan := (Submodule.mem_inf.mp hd).2
  change d ∈ Submodule.span (Qp p) _ at hspan
  clear hd
  induction hspan using Submodule.span_induction with
  | mem y h => exact h a ha c hc
  | zero => rw [map_zero,smul_zero]
  | add x y _ _ hx hy => rw [map_add,hx,hy,smul_add]
  | smul b x _ hx => rw [map_smul,hx,smul_comm]

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.part_scalar
