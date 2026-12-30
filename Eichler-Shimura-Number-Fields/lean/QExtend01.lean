import QCSA01
/-! Actual scalar extension isomorphisms for the symbols in the Brauer argument. -/
set_option autoImplicit false
open Module QuaternionAlgebra
open scoped TensorProduct
noncomputable section
namespace NumberFieldES.Block

variable {T E : Type} [Field T] [CharZero T] [Field E] [CharZero E] [Algebra T E]

/-- Base change of a symbol with chosen parameters, without assuming simplicity
of tensor products. -/
def changeSymbol {a b : T} {a' b' : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (ea : algebraMap T E a = a') (eb : algebraMap T E b = b') :
    (E ⊗[T] (symbolCSA a b ha hb)) ≃ₐ[E] (symbolCSA a' b' ha' hb') := by
  let V := E ⊗[T] QuaternionAlgebra T a 0 b
  let f : QuaternionAlgebra T a 0 b →ₐ[T] V := Algebra.TensorProduct.includeRight
  let Q : QuaternionAlgebra.Basis V a 0 b := (QuaternionAlgebra.Basis.self T).compHom f
  let B : QuaternionAlgebra.Basis V a' 0 b' :=
    { i := Q.i
      j := Q.j
      k := Q.k
      i_mul_i := by rw [Q.i_mul_i, ← ea, algebraMap_smul, zero_smul, zero_smul]
      j_mul_j := by rw [Q.j_mul_j, ← eb, algebraMap_smul]
      i_mul_j := Q.i_mul_j
      j_mul_i := by rw [Q.j_mul_i, zero_smul, zero_smul] }
  have h := faithful_quaternion B ha' hb'
  have he : finrank E (QuaternionAlgebra E a' 0 b') = finrank E V := by
    dsimp [V]
    rw [Module.finrank_baseChange, QuaternionAlgebra.finrank_eq_four,
      QuaternionAlgebra.finrank_eq_four]
  have hs : Function.Surjective B.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
      (f := B.liftHom.toLinearMap)).mp h
  exact (AlgEquiv.ofBijective B.liftHom ⟨h,hs⟩).symm

def extendSymbol (E : Type) [Field E] [CharZero E] [Algebra T E]
    (a b : T) (ha : a ≠ 0) (hb : b ≠ 0) : CSA E :=
  symbolCSA (algebraMap T E a) (algebraMap T E b)
    ((map_ne_zero_iff _ (algebraMap T E).injective).mpr ha)
    ((map_ne_zero_iff _ (algebraMap T E).injective).mpr hb)

def extendIso (E : Type) [Field E] [CharZero E] [Algebra T E]
    (a b : T) (ha : a ≠ 0) (hb : b ≠ 0) :
    (E ⊗[T] symbolCSA a b ha hb) ≃ₐ[E] extendSymbol E a b ha hb :=
  changeSymbol ha hb ((map_ne_zero_iff _ (algebraMap T E).injective).mpr ha)
    ((map_ne_zero_iff _ (algebraMap T E).injective).mpr hb) rfl rfl

end NumberFieldES.Block
