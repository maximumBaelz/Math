
import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 1200000
open IsLocalRing Polynomial
namespace NumberFieldES.ResidueNorm

theorem finite_repr {K : Type} [Field K] [Finite K] (s d : K)
    (hs : 4 - s^2 ≠ 0) (hd : d ≠ 0) :
    ∃ x y : K, x^2 + x*y*s + y^2 = d ∧ 2*x+y*s ≠ 0 := by
  let _ := Fintype.ofFinite K
  have exists_pair : ∃ x y : K, x^2 + x*y*s + y^2 = d := by
    by_cases h2 : ringChar K = 2
    · obtain ⟨y,hy⟩ := FiniteField.isSquare_of_char_two h2 d
      exact ⟨0,y,by simp [sq,hy]⟩
    let f : K[X] := X^2 - C d
    let g : K[X] := C (4-s^2) * X^2 + C 0 * X + C 0
    have hf : degree f = 2 := degree_X_pow_sub_C (by decide : 0 < 2) _
    have hg : degree g = 2 := degree_quadratic hs
    obtain ⟨a,b,hab⟩ := FiniteField.exists_root_sum_quadratic hf hg
      (FiniteField.odd_card_of_char_ne_two h2)
    simp only [f,g,eval_sub,eval_pow,eval_X,eval_C,eval_add,eval_mul] at hab
    exact ⟨a-s*b,2*b,by linear_combination hab⟩
  obtain ⟨x,y,h⟩ := exists_pair
  by_cases hx : 2*x + y*s = 0
  · refine ⟨y,x,by linear_combination h, ?_⟩
    intro hy
    have hx0 : (4-s^2)*x = 0 := by linear_combination 2*hx - s*hy
    have hy0 : (4-s^2)*y = 0 := by linear_combination 2*hy - s*hx
    rw [(mul_eq_zero.mp hx0).resolve_left hs, (mul_eq_zero.mp hy0).resolve_left hs] at h
    exact hd (by simpa using h.symm)
  · exact ⟨x,y,h,hx⟩

theorem hensel_repr {R : Type} [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
    (s d : R) (hs : IsUnit (4 - s^2)) (hd : IsUnit d) :
    ∃ x y : R, x^2 + x*y*s + y^2 = d := by
  have hs' : (4 : ResidueField R) - (residue R s)^2 ≠ 0 := by
    simpa only [map_sub,map_ofNat,map_pow] using (residue_ne_zero_iff_isUnit _).mpr hs
  obtain ⟨x,y,h,h'⟩ := finite_repr _ _ hs' ((residue_ne_zero_iff_isUnit _).mpr hd)
  obtain ⟨a,rfl⟩ := residue_surjective (R := R) x
  obtain ⟨b,rfl⟩ := residue_surjective (R := R) y
  let f : R[X] := X^2 + (C (b*s) * X + C (b^2-d))
  have hf : f.Monic := monic_X_pow_add degree_linear_lt
  have ha : f.eval a ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    simp only [f,eval_pow,eval_X,eval_C,eval_add,eval_mul]
    simp only [map_pow,map_mul,map_add,map_sub]
    linear_combination h
  have hd' : IsUnit (f.derivative.eval a) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simp only [f,derivative_X_pow,derivative_add,derivative_mul,derivative_X,derivative_C]
    simpa [one_add_one_eq_two,map_ofNat] using h'
  obtain ⟨z,hz,-⟩ := HenselianLocalRing.is_henselian f hf a ha hd'
  simp only [IsRoot.def,f,eval_pow,eval_X,eval_C,eval_add,eval_mul] at hz
  exact ⟨z,b,by linear_combination hz⟩

end NumberFieldES.ResidueNorm
#print axioms NumberFieldES.ResidueNorm.hensel_repr
