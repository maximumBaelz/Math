import Primitive
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

namespace Rows

def c : I → ℝ := Sum.elim (fun _ => 0) (fun i => (i.1:ℝ)+1)
def d : I → ℝ := Sum.elim (fun _ => 1) (fun i => (i.2:ℝ))
def keep : I → ℝ :=
  Sum.elim (fun _ => 1) (fun i => if Nat.Coprime (i.1+1) i.2.natAbs then 1 else 0)
def U (x : ℝ) (i : I) := c i*x+d i
def V (y : ℝ) (i : I) := c i*y
def den (x y : ℝ) (i : I) := U x i ^ 2 + V y i ^ 2

theorem denom_pos (x : ℝ) {y : ℝ} (hy : 0 < y) (i : I) : 0 < den x y i := by
  rcases i with i|⟨n,k⟩
  · simp [den,U,V,c,d]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos
      (mul_pos (by change 0 < (n:ℝ)+1; positivity) hy))

theorem formula (x y : ℝ) (i : I) :
    term x y i = keep i * y^2 / den x y i ^ 2 := by
  rcases i with i|⟨n,k⟩
  · simp [term,keep,den,U,V,c,d]
  · simp only [term,Sum.elim_inr,weight,keep,den,U,V,c,d]
    split <;> simp

theorem shift (x y t : ℝ) (i : I) (hy : 0 < y) :
    term (x+y*t) y i = term x y i *
      Kernel.f 0 (ax (U x i) (V y i)) (byCoord (U x i) (V y i)) t := by
  have hp := denom_pos x hy i
  have hq : Kernel.q (ax (U x i) (V y i)) (byCoord (U x i) (V y i)) t =
      den (x+y*t) y i / den x y i := by
    unfold Kernel.q ax byCoord
    change 0 < U x i ^ 2 + V y i ^ 2 at hp
    unfold den
    field_simp
    unfold U V
    ring
  rw [formula,formula,Kernel.f,hq,Kernel.u,zero_mul,add_zero,one_div,inv_div,div_pow,
    div_mul_eq_mul_div,← mul_div_assoc]
  field_simp

theorem stretch (x y t : ℝ) (i : I) (hy : 0 < y) :
    term x (y+y*t) i = term x y i *
      Kernel.f 1 (2*byCoord (U x i) (V y i)) (byCoord (U x i) (V y i)) t := by
  have hp := denom_pos x hy i
  have hq : Kernel.q (2*byCoord (U x i) (V y i)) (byCoord (U x i) (V y i)) t =
      den x (y+y*t) i / den x y i := by
    unfold Kernel.q byCoord
    change 0 < U x i ^ 2 + V y i ^ 2 at hp
    unfold den
    field_simp
    unfold V
    ring
  rw [formula,formula,Kernel.f,hq,Kernel.u,one_mul,div_div_eq_mul_div,div_pow,
    div_mul_eq_mul_div,← mul_div_assoc]
  field_simp

variable {X : Type*} {p : X} {a : Axes p} {T : X → ℝ} {x y A : ℝ}

def asOrbit (hy : 1/2 ≤ y)
    (hx : (fun t => T (a.x t)^2) =ᶠ[𝓝 0] fun t => A^2 * series (x+y*t) y)
    (hz : (fun t => T (a.y t)^2) =ᶠ[𝓝 0] fun t => A^2 * series x (y+y*t)) :
    Orbit a T (A*y) where
  I := I
  id := Sum.inl ()
  m i := A^2 * term x y i
  u := U x
  v := V y
  pos := denom_pos x (by linarith : 0 < y)
  idv := zero_mul y
  nonneg := by
    rintro (i|i)
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact mul_nonneg (sq_nonneg _) (weight_nonneg ..)
  identity := (mul_pow A y 2).symm
  sum := (sum_all x hy).summable.mul_left _
  horiz := hx.trans <| Eventually.of_forall fun t => by
    dsimp only [series]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [shift x y t i (by linarith), mul_assoc]
  vert := hz.trans <| Eventually.of_forall fun t => by
    dsimp only [series]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [stretch x y t i (by linarith), mul_assoc]
end Rows
end Fill

