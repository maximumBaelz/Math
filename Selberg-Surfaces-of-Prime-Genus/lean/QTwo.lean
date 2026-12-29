import AOrderConic
import AOrderPrimitive

/-!
# The two local cases at the prime two

For a = 8m+1 the substitution z = 2u+1 reduces the square-root problem
to u² + u − 2m = 0, which has a simple root modulo two. For a = 5
modulo eight and an odd t there is no primitive solution of
z² = a x² + 2t y² even modulo eight.
-/

set_option autoImplicit false
noncomputable section
namespace Selberg.QuaternionOrder
open Polynomial

lemma sqrt_one_mod_eight {a : ℕ} (ha : a ≡ 1 [MOD 8]) :
    ∃ z : ℚ_[2], z^2 = a := by
  have hmod : a % 8 = 1 := ha
  let m := a / 8
  have he : a = 8*m+1 := by unfold m; omega
  let P : Polynomial ℤ := X^2 + X - C (2*m : ℤ)
  have heval (x : ℤ_[2]) : P.aeval x = x^2+x-2*(m : ℤ_[2]) := by
    unfold P
    rw [map_sub,map_add,map_pow,aeval_X,aeval_C]
    simp
  have hv : P.aeval (0 : ℤ_[2]) = ((-(2*m : ℤ)) : ℤ_[2]) := by simp [heval]
  have hd : P.derivative.aeval (0 : ℤ_[2]) = 1 := by simp [P]
  have h : ‖P.aeval (0 : ℤ_[2])‖ < ‖P.derivative.aeval (0 : ℤ_[2])‖^2 := by
    rw [hv,hd,norm_one,one_pow]
    apply PadicInt.norm_intCast_lt_one_iff.mpr
    change (2 : ℤ) ∣ -(2 * (m : ℤ))
    exact dvd_neg.mpr (dvd_mul_right _ _)
  obtain ⟨u,hu,_⟩ := hensels_lemma h
  have heq : u^2 + u - 2*(m : ℤ_[2]) = 0 := by rw [← heval]; exact hu
  have hq : (u : ℚ_[2])^2 + u - 2*(m : ℚ_[2]) = 0 := by
    exact_mod_cast congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) heq
  refine ⟨2*(u : ℚ_[2])+1, ?_⟩
  rw [he]
  push_cast
  linear_combination 4 * hq

theorem two_unit {a b : ℕ} (ha : a ≡ 1 [MOD 8]) :
    ¬ ConicAnisotropic ℚ_[2] (a:ℚ) (b:ℚ) := by
  intro h
  obtain ⟨z,hz⟩ := sqrt_one_mod_eight ha
  exact one_ne_zero (h z 1 0 (by simpa using hz)).2.1

private lemma mod8_obstruction {z x y b : ZMod 8} (hb : b = 2 ∨ b = 6)
    (he : z^2 = 5*x^2 + b*y^2) (hp : z = 1 ∨ x = 1 ∨ y = 1) : False := by
  have h : ∀ u v : ZMod 8,
      1 ≠ 5*u^2 + 2*v^2 ∧ 1 ≠ 5*u^2 + 6*v^2 ∧
      u^2 ≠ 5 + 2*v^2 ∧ u^2 ≠ 5 + 6*v^2 ∧
      u^2 ≠ 5*v^2 + 2 ∧ u^2 ≠ 5*v^2 + 6 := by decide
  rcases hp with rfl|rfl|rfl
  · rcases hb with rfl|rfl
    · exact (h x y).1 (by simpa using he)
    · exact (h x y).2.1 (by simpa using he)
  · rcases hb with rfl|rfl
    · exact (h z y).2.2.1 (by simpa using he)
    · exact (h z y).2.2.2.1 (by simpa using he)
  · rcases hb with rfl|rfl
    · exact (h z x).2.2.2.2.1 (by simpa using he)
    · exact (h z x).2.2.2.2.2 (by simpa using he)

theorem two_ram {a t : ℕ} (ha : a ≡ 5 [MOD 8]) (ht : Odd t) :
    ConicAnisotropic ℚ_[2] (a:ℚ) ((2*t:ℕ):ℚ) := by
  by_contra hn
  obtain ⟨z,x,y,he,hp⟩ := primitive_triple hn
  let f : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have ha' : (a : ZMod 8) = 5 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff a 5 8).mpr ha
  have ht' : ((2*t : ℕ) : ZMod 8) = 2 ∨ ((2*t : ℕ) : ZMod 8) = 6 := by
    obtain ⟨m,rfl⟩ := ht
    have h : 2*(2*m+1) ≡ 2 [MOD 8] ∨ 2*(2*m+1) ≡ 6 [MOD 8] := by
      unfold Nat.ModEq
      omega
    rcases h with h|h
    · left
      simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    · right
      simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hh := congrArg f he
  simp only [map_pow,map_add,map_mul,map_natCast,ha'] at hh
  refine mod8_obstruction ht' hh ?_
  rcases hp with rfl|rfl|rfl <;> simp

end Selberg.QuaternionOrder
