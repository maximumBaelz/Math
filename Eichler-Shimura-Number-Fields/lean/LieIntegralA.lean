import LieOrderB
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie

variable {K : Type} [Field K] {P : Pair K ℂ} {N : ℕ}

/-- A choice of the integral basis in EndRank. -/
structure Lattice (P : Pair K ℂ) (N : ℕ) where
  b : Multiplicative (Fin N → ℤ) →* (P.A.X ⟶ P.A.X)
  inj : Function.Injective b
  mem : ∀ f, f ∈ Set.range b ↔ IsMonHom f

namespace Lattice
variable (I : Lattice P N)

theorem ofRank (h : P.A.EndRank N) : Nonempty (Lattice P N) := by
  obtain ⟨b, hb, hm⟩ := h
  exact ⟨b, hb, hm⟩

structure Integral (_I : Lattice P N) where
  val : Fin N → ℤ

def coord : I.Integral ≃ (Fin N → ℤ) where
  toFun := Integral.val
  invFun := Integral.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup I.Integral := I.coord.addCommGroup

def equiv : I.Integral ≃ EndZ P := Equiv.ofBijective
  (fun x => ⟨I.b (.ofAdd x.val), (I.mem _).mp ⟨_, rfl⟩⟩) (by
    constructor
    · intro x y h
      exact I.coord.injective (Multiplicative.ofAdd.injective (I.inj (congrArg Subtype.val h)))
    · intro f
      obtain ⟨z, hz⟩ := (I.mem f.val).mpr f.property
      exact ⟨⟨z.toAdd⟩, Subtype.ext hz⟩)

def fn (x : I.Integral) := (I.equiv x).val
theorem inj_fn : Function.Injective I.fn := fun _ _ h => I.equiv.injective (Subtype.ext h)
instance mon (x : I.Integral) : IsMonHom (I.fn x) := (I.equiv x).property

instance : One I.Integral := ⟨I.equiv.symm ⟨𝟙 _, inferInstance⟩⟩
instance : Mul I.Integral := ⟨fun a b => I.equiv.symm ⟨I.fn b ≫ I.fn a, inferInstance⟩⟩

@[simp] theorem fn_zero : I.fn 0 = 1 := I.b.map_one
@[simp] theorem fn_one : I.fn 1 = 𝟙 _ := congrArg Subtype.val (I.equiv.apply_symm_apply _)
@[simp] theorem fn_add (a b : I.Integral) : I.fn (a + b) = I.fn a * I.fn b :=
  I.b.map_mul (.ofAdd a.val) (.ofAdd b.val)
@[simp] theorem fn_mul (a b : I.Integral) : I.fn (a * b) = I.fn b ≫ I.fn a :=
  congrArg Subtype.val (I.equiv.apply_symm_apply _)
@[simp] theorem fn_inv (f : EndZ P) : I.fn (I.equiv.symm f) = f.val :=
  congrArg Subtype.val (I.equiv.apply_symm_apply _)

/-- Addition uses the group law of A, multiplication is composition. -/
instance : Ring I.Integral where
  mul_assoc a b c := by apply I.inj_fn; rw [fn_mul, fn_mul, fn_mul, fn_mul, Category.assoc]
  one_mul a := by apply I.inj_fn; rw [fn_mul, fn_one, Category.comp_id]
  mul_one a := by apply I.inj_fn; rw [fn_mul, fn_one, Category.id_comp]
  left_distrib a b c := by apply I.inj_fn; rw [fn_mul, fn_add, mul_comp, fn_add, fn_mul, fn_mul]
  right_distrib a b c := by apply I.inj_fn; rw [fn_mul, fn_add, comp_mul, fn_add, fn_mul, fn_mul]
  zero_mul a := by apply I.inj_fn; rw [fn_mul, fn_zero, comp_one]
  mul_zero a := by apply I.inj_fn; rw [fn_mul, fn_zero, one_comp]

def linear : I.Integral ≃ₗ[ℤ] (Fin N → ℤ) :=
  (show I.Integral ≃+ (Fin N → ℤ) from { I.coord with map_add' := fun _ _ => rfl }).toIntLinearEquiv

instance : Module.Free ℤ I.Integral := Module.Free.of_equiv I.linear.symm
instance : Module.Finite ℤ I.Integral := Module.Finite.of_surjective I.linear.symm.toLinearMap
  I.linear.symm.surjective

theorem domain (hc : ∀ f g : EndZ P, f.val ≠ 1 → f.val ≫ g.val = 1 → g.val = 1) :
    IsDomain I.Integral := by
  have : Nontrivial I.Integral := ⟨1, 0, by
    intro h
    apply P.simple.1
    rw [← I.fn_one, h, fn_zero]⟩
  have : NoZeroDivisors I.Integral := by
    constructor
    intro a b hab
    by_cases hb : b = 0
    · exact Or.inr hb
    left
    apply I.inj_fn
    rw [fn_zero]
    have hn : I.fn b ≠ 1 := fun e => hb (I.inj_fn (e.trans I.fn_zero.symm))
    exact hc (I.equiv b) (I.equiv a) hn ((I.fn_mul a b).symm.trans
      ((congrArg I.fn hab).trans I.fn_zero))
  exact NoZeroDivisors.to_isDomain _

end Lattice
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.Lattice.domain