import RankinRows
import Consequences

/-!
# The hexagonal Epstein minimum and the primitive constant

The two classical inputs here involve only the **unrestricted** lattice.
`Minimal` compares determinant-one forms of exponent two.  The arithmetic
identity `HexagonalValue` is stated for the integral form with discriminant
−3, before rescaling to covolume one.  Neither input mentions a primitive
row, the quotient, an infimum, or the metric comparison.
-/

set_option autoImplicit false
noncomputable section
open Real Set UpperHalfPlane
namespace Fill.Surface
namespace Rankin
open Rows

def hex : ℍ := ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, by positivity⟩

def hexForm (v : Row) : ℝ :=
  (v.1 : ℝ)^2 + (v.1 : ℝ) * (v.2 : ℝ) + (v.2 : ℝ)^2

def hexTerm (v : Row) : ℝ := 1 / (hexForm v)^2

/-- Rankin's minimization theorem at exponent two in upper half-plane coordinates. -/
def Minimal : Prop := ∀ z : ℍ, epstein hex ≤ epstein z

/-- The unrestricted representation series of the integral hexagonal form. -/
def HexagonalValue : Prop := (∑' v, hexTerm v) = 6 * zeta 2 * L₃

lemma height_hex : hex.im^2 = 3/4 := by
  change (Real.sqrt 3 / 2)^2 = _
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

lemma norm_hex (v : Row) :
    Complex.normSq ((v.1 : ℂ) * hex + (v.2 : ℂ)) = hexForm v := by
  have hx : hex.re = 1/2 := rfl
  have hy := height_hex
  simp [Complex.normSq_apply, hexForm, hx]
  nlinarith [congrArg (fun a : ℝ => (v.1 : ℝ)^2 * a) hy]

lemma kernel_hex (v : Row) : kernel hex v = 3/4 * hexTerm v := by
  rw [kernel, height_hex, norm_hex, hexTerm, ← mul_div_assoc, mul_one]

theorem hex_summable : Summable hexTerm := by
  have h := (unrestricted hex).summable.mul_left (4/3)
  convert h using 1
  funext v
  rw [kernel_hex]
  ring

theorem epstein_hex : epstein hex = 3/4 * ∑' v, hexTerm v := by
  rw [epstein, ← tsum_mul_left]
  exact tsum_congr kernel_hex

theorem least_hex (hmin : Minimal) : minimum = E hex := by
  refine le_antisymm (least.2 ⟨pr hex, rfl⟩) ?_
  obtain ⟨p,hp⟩ := least.1
  obtain ⟨z,rfl⟩ := Quotient.exists_rep p
  rw [← hp]
  have h := hmin z
  rw [epstein_eq, epstein_eq, zeta_four] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (π^4 / 90))).mp h

theorem primitive_hex (hval : HexagonalValue) :
    E hex = 9 * zeta 2 * L₃ / (4 * zeta 4) := by
  have h := epstein_hex
  rw [epstein_eq, show (∑' v, hexTerm v) = _ from hval] at h
  have hz : 0 < zeta 4 := by rw [zeta_four]; positivity
  apply (eq_div_iff (by positivity : 4 * zeta 4 ≠ 0)).mpr
  linarith

end Rankin

theorem rankinValue_of_epstein (hmin : Rankin.Minimal) (hval : Rankin.HexagonalValue) :
    RankinValue := by
  unfold RankinValue
  rw [Rankin.least_hex hmin, Rankin.primitive_hex hval, Rankin.zeta_two, Rankin.zeta_four]
  have := Real.pi_pos
  field_simp
  ring

end Fill.Surface
