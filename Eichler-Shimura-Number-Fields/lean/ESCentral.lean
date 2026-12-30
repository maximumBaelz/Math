import ESRosatiTrace
import ESBlock
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Matrix
open scoped Classical
namespace NumberFieldES.Definite
variable {D E : Type} [Field E] [DivisionRing D] [CharZero D] [Algebra E D]
    [Algebra.IsCentral E D] {J : D → D}

theorem centre_fixed (B : RationalForm D J) (hc : ∀ d e, Commute (d + J d) e)
    (hd : Module.finrank E D = 4) (c : E) : J (algebraMap E D c) = algebraMap E D c := by
  let z := algebraMap E D c
  have hzc (x : D) : Commute z x := Algebra.commutes c x
  have hz (x : D) : Commute (J z) x := by
    simpa using (hc z x).sub_left (hzc x)
  have hj (x y : D) : J (x*y) = J y * J x := by
    apply sub_eq_zero.mp
    by_contra e
    have hp := B.positive _ e
    have h (u : D) : B.B u (J (x*y) - J y * J x) = 0 := by
      rw [map_sub,← mul_one (J (x*y)),← B.adjoint,mul_assoc,←B.adjoint,B.adjoint x]
      simp
    exact hp.ne (h _).symm
  by_contra hn
  have nz : z - J z ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hcom (x y : D) : Commute x y := by
    have h : Commute ((z-J z)*x) y := by
      have he : (z-J z)*x = (z*x+J (z*x)) - (J z)*(x+J x) := by
        rw [hj,(hz (J x)).eq.symm,mul_add,sub_mul]
        abel
      rw [he]
      exact (hc _ y).sub_left ((hz y).mul_left (hc x y))
    apply mul_left_cancel₀ nz
    rw [← mul_assoc, h.eq, ← mul_assoc, ((hzc y).sub_left (hz y)).eq.symm, mul_assoc]
  have hr : Module.finrank E D = 1 := by
    apply (finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).mpr
    intro x
    have h : x ∈ Subalgebra.center E D := Subalgebra.mem_center_iff.mpr (fun y => (hcom y x).eq)
    rw [Algebra.IsCentral.center_eq_bot,Algebra.mem_bot] at h
    obtain ⟨u,hu⟩ := h
    exact ⟨u, by rw [Algebra.smul_def,mul_one,hu]⟩
  omega

theorem on_range {F D V W : Type} [Field F] [Ring D] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] (j : W →ₗ[F] V) (inj : Function.Injective j)
    (R : D →+* Module.End F V)
    (stable : ∀ d x, R d (j x) ∈ Set.range j) :
    ∃ a : D →+* Module.End F W, ∀ d x, j (a d x) = R d (j x) := by
  choose f hf using stable
  let A (d : D) : Module.End F W := {
    toFun := f d
    map_add' x y := inj (by rw [map_add j, hf,hf,hf,map_add,map_add])
    map_smul' c x := inj (by simp only [RingHom.id_apply,map_smul j,hf,map_smul]) }
  have h (d : D) (x : W) : j (A d x) = R d (j x) := hf d x
  let a : D →+* Module.End F W := {
    toFun := A
    map_zero' := by ext x; apply inj; rw [h,map_zero]; simp
    map_one' := by ext x; apply inj; rw [h,map_one]; rfl
    map_add' := by intro x y; ext w; apply inj; rw [h,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,h,h]
    map_mul' := by intro x y; ext w; apply inj; rw [h,map_mul,Module.End.mul_apply,Module.End.mul_apply,h,h] }
  exact ⟨a,h⟩

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.centre_fixed
#print axioms NumberFieldES.Definite.on_range
