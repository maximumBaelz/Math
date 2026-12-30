import Mathlib

/-! The discriminant of a cyclotomic trace is a unit away from its order. -/
set_option autoImplicit false
noncomputable section
namespace NumberFieldES.TateAction

open Finset

private theorem int_geom {n : ℕ} {w : ℂ} (hi : IsIntegral ℤ w)
    (hw : w^n = 1) (h : w ≠ 1) :
    IsIntegral ℤ ((n : ℂ)/(1-w)) := by
  have hz : ∑ i ∈ range n, w^i = 0 :=
    (mul_eq_zero.mp (show (∑ i ∈ range n, w^i)*(w-1) = 0 by
      rw [geom_sum_mul,hw,sub_self])).resolve_right (sub_ne_zero.mpr h)
  have he : (n : ℂ)/(1-w) = ∑ i ∈ range n, ∑ j ∈ range i, w^j := by
    apply (div_eq_iff (sub_ne_zero.mpr h.symm)).mpr
    rw [sum_mul]
    simp only [geom_sum_mul_neg, sum_sub_distrib, hz, sub_zero, sum_const,
      card_range, nsmul_eq_mul, mul_one]
  rw [he]
  exact IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => hi.pow j

theorem int_disc {n : ℕ} (hn : 2 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    {E : Subfield ℂ} {t : E} (hs : (t : ℂ) = ζ + ζ⁻¹) :
    IsIntegral ℤ t ∧ 4 - t^2 ≠ 0 ∧ IsIntegral ℤ ((n : E)^2 / (4-t^2)) := by
  have ht : algebraMap E ℂ t = ζ+ζ⁻¹ := hs
  have hp : 0 < n := by omega
  have hi := hζ.isIntegral hp
  have hi' := hζ.inv.isIntegral hp
  have hw : ζ^2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) hn
  have hw' : (ζ⁻¹)^2 ≠ 1 := hζ.inv.pow_ne_one_of_pos_of_lt (by decide) hn
  have hf : algebraMap E ℂ (4-t^2) = (1-ζ^2)*(1-(ζ⁻¹)^2) := by
    rw [map_sub,map_pow,ht,map_ofNat]
    have h0 := hζ.ne_zero hp.ne'
    field_simp
    ring
  refine ⟨(isIntegral_algebraMap_iff (B := ℂ)).mp (by rw [ht]; exact hi.add hi'),?_,?_⟩
  · apply (map_ne_zero_iff _ (algebraMap E ℂ).injective).mp
    rw [hf]
    exact mul_ne_zero (sub_ne_zero.mpr hw.symm) (sub_ne_zero.mpr hw'.symm)
  · apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [map_div₀,map_pow,map_natCast,hf,sq,← div_mul_div_comm]
    exact (int_geom (hi.pow 2) (by rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]) hw).mul
      (int_geom (hi'.pow 2) (by rw [← pow_mul,Nat.mul_comm,pow_mul,hζ.inv.pow_eq_one,one_pow]) hw')

end NumberFieldES.TateAction
