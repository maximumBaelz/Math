import Dilation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
namespace Lift

/-- Hermite reduction at the first column of diag(N,1)g. -/
theorem triangle {N : ℕ} (hn : 0 < N) (g : SL(2, ℤ)) :
    ∃ (h : SL(2, ℤ)) (r k b : ℤ), r ≠ 0 ∧ r*k = (N:ℤ) ∧
      r*h 0 0 = N*g 0 0 ∧ r*h 1 0 = g 1 0 ∧
      h 0 0*b + h 0 1*k = N*g 0 1 ∧ h 1 0*b + h 1 1*k = g 1 1 := by
  let u : ℤ := N*g 0 0
  let v : ℤ := g 1 0
  let r : ℤ := Int.gcd u v
  obtain ⟨A,hA⟩ := Int.gcd_dvd_left u v
  obtain ⟨C,hC⟩ := Int.gcd_dvd_right u v
  change u = r*A at hA
  change v = r*C at hC
  have det : u*g 1 1 - (N:ℤ)*g 0 1*v = (N:ℤ) := by
    have hg := g.det_coe
    rw [Matrix.det_fin_two] at hg
    unfold u v
    linear_combination (N:ℤ)*hg
  let k := A*g 1 1-(N:ℤ)*g 0 1*C
  have hk : r*k = (N:ℤ) := by
    rw [hA,hC] at det
    unfold k
    linear_combination det
  have hr : r ≠ 0 := left_ne_zero_of_mul (by rw [hk]; exact_mod_cast hn.ne')
  let B := -Int.gcdB u v
  let D := Int.gcdA u v
  have he : A*D-B*C = 1 := by
    apply mul_left_cancel₀ hr
    have hh : r = u*D + v*(-B) := by simpa [B,D] using Int.gcd_eq_gcd_ab u v
    rw [hA,hC] at hh
    linear_combination -hh
  let h : SL(2, ℤ) := ⟨!![A,B;C,D],by simpa [Matrix.det_fin_two] using he⟩
  refine ⟨h,r,k,D*(N:ℤ)*g 0 1-B*g 1 1,hr,hk,hA.symm,hC.symm,?_,?_⟩
  · change A*_ + B*k = _
    unfold k
    linear_combination (N:ℤ)*g 0 1*he
  · change C*_ + D*k = _
    unfold k
    linear_combination g 1 1*he

theorem frac {A B C D a b c d N r k w z : ℂ} (hk : k ≠ 0)
    (h1 : r*A = N*a) (h2 : r*C = c)
    (h3 : A*w+B*k = N*b) (h4 : C*w+D*k = d) :
    N*((a*z+b)/(c*z+d)) =
    (A*((r*z+w)/k)+B)/(C*((r*z+w)/k)+D) := by
  have e1 : A*((r*z+w)/k)+B = (N*(a*z+b))/k := by
    rw [← mul_div_assoc, div_add' _ _ _ hk]
    congr 1
    linear_combination z*h1 + h3
  have e2 : C*((r*z+w)/k)+D = (c*z+d)/k := by
    rw [← mul_div_assoc, div_add' _ _ _ hk]
    congr 1
    linear_combination z*h2 + h4
  rw [e1,e2,div_div_div_cancel_right₀ hk,← mul_div_assoc]


theorem affine {N : ℕ} (hn : 0 < N) (g : SL(2, ℤ)) :
    ∃ (h : SL(2, ℤ)) (s t : ℝ) (j : ℤ), 0 < s ∧ s*((N^2:ℕ):ℝ) = j • (N:ℝ) ∧
      ∀ x y (hy : 0 < y) (hs : 0 < s*y),
       (N:ℂ) * ((g • point x y hy : ℍ):ℂ) =
         ((h • point (s*x+t) (s*y) hs : ℍ):ℂ) := by
  obtain ⟨h,r,k,b,hr,hk,h1,h2,h3,h4⟩ := triangle hn g
  have kp : k ≠ 0 := right_ne_zero_of_mul (by rw [hk]; exact_mod_cast hn.ne')
  have hkr : (r:ℝ)*k = (N:ℝ) := by exact_mod_cast hk
  have hkp : (k:ℝ) ≠ 0 := by exact_mod_cast kp
  have hre : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  have hpos : 0 < (r:ℝ)/k := by
    rw [show (r:ℝ)/k = (r*k:ℝ)/(k:ℝ)^2 by field_simp, hkr]
    exact div_pos (by positivity) (sq_pos_of_ne_zero hkp)
  refine ⟨h,(r:ℝ)/k,(b:ℝ)/k,r^2,hpos,?_,?_⟩
  · rw [Nat.cast_pow, zsmul_eq_mul,Int.cast_pow, ← hkr]
    field_simp
  intro x y hy hs
  have kc : (k:ℂ) ≠ 0 := by exact_mod_cast kp
  have e : (point (r/k*x+b/k) (r/k*y) hs:ℂ) =
      ((r:ℂ)*(point x y hy:ℂ)+b)/k := by
    have pt (l m : ℝ) (hm : 0 < m) : (point l m hm:ℂ) = (l:ℂ)+(m:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [point]
    rw [pt,pt]
    push_cast
    ring
  rw [action,action,e]
  apply frac kc <;> exact_mod_cast (by assumption)

end Lift
end Fill

