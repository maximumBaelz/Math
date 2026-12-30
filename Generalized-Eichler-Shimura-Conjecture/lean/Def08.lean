import ESDefinite
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace NumberFieldES.Definite
variable {D K V : Type} [DivisionRing D] [CharZero D]
  [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
open LinearMap (trace)

/-- Polarize the positive rational values of the trace at a single auxiliary
prime. No trace on the abstract division ring is postulated. -/
theorem form_of_adjoint (A : D →+* Module.End K V) (hi : Function.Injective A)
    (ψ : LinearMap.BilinForm K V) (ha : ψ.IsAlt) (hn : ψ.Nondegenerate)
    (hadj : ∀ x : D, ∃ (y : D) (q : ℚ),
      (∀ u v, ψ (A x u) v = ψ u (A y v)) ∧ (x ≠ 0 → 0 < q) ∧
      trace K V (A x * A y) = q) :
    ∃ J : D → D, Nonempty (RationalForm D J) ∧ ∀ d u v, ψ (A d u) v = ψ u (A (J d) v) := by
  choose J q hj hq htr using hadj
  have uniq (x y : D) (h : ∀ u v, ψ (A x u) v = ψ u (A y v)) : J x = y := by
    apply hi
    apply LinearMap.ext
    intro v
    apply sub_eq_zero.mp
    apply hn.2
    intro u
    rw [map_sub,←h,←hj,sub_self]
  have skew (u v : V) : ψ u v = -ψ v u := by
    have hh := ha (u+v)
    simpa [map_add,ha u,ha v,eq_neg_iff_add_eq_zero,add_comm] using hh
  have hjj (x) : J (J x) = x := uniq _ _ fun u v => by rw [skew, ← hj, skew u]
  have ja (x y) : J (x+y) = J x+J y := uniq _ _ fun u v => by
    simp [map_add,hj]
  have jm (x y) : J (x*y) = J y*J x := uniq _ _ fun u v => by
    simp [map_mul,Module.End.mul_apply,hj]
  let b (x y : D) := q (x+y)-q x-q y
  have sb (x y) : b x y = b y x := by unfold b; rw [add_comm x y]; ring
  have bt (x y) : (b x y : K) = trace K V (A x*A (J y)) + trace K V (A y*A (J x)) := by
    unfold b
    simp only [Rat.cast_sub, ← htr, ja, map_add, mul_add, add_mul]
    abel
  have ba (x y z) : b (x+y) z = b x z + b y z := by
    apply Rat.cast_injective (α := K)
    rw [Rat.cast_add,bt,bt,bt,ja]
    simp only [map_add, mul_add, add_mul]
    abel
  let right (x : D) : D →ₗ[ℚ] ℚ := (AddMonoidHom.mk' (b x) (fun y z => by
    rw [sb,ba,sb y x,sb z x])).toRatLinearMap
  let B : LinearMap.BilinForm ℚ D := (AddMonoidHom.mk' right (fun x y => by
    apply LinearMap.ext
    intro z
    exact ba x y z)).toRatLinearMap
  have pos (x : D) (hx : x ≠ 0) : 0 < B x x := by
    have h : b x x = q x + q x := by
      apply Rat.cast_injective (α := K)
      rw [Rat.cast_add, bt,htr]
    change 0 < b x x
    rw [h]
    exact add_pos (hq x hx) (hq x hx)
  have ad (d x y : D) : B (d*x) y = B x (J d*y) := by
    change b (d*x) y = b x (J d*y)
    apply Rat.cast_injective (α := K)
    rw [bt,bt,jm,jm,hjj]
    simp only [map_mul A]
    simp only [mul_assoc]
    rw [LinearMap.trace_mul_comm K (A d), LinearMap.trace_mul_comm K (A (J d))]
    simp only [mul_assoc]
  exact ⟨J, ⟨⟨B,⟨sb⟩,pos,hjj,ad⟩⟩,hj⟩

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.form_of_adjoint
