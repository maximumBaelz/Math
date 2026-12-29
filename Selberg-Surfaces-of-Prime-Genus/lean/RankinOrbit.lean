import RankinTriangle
import RankinCount

/-!
# Three-term orbits of hexagonal rotations

The rotation R sends (c,d) to (−d,c+d). It preserves the hexagonal
form Q, and R³ is negation. For any point of the upper half-plane we
divide squared lengths by Q. The parameter s below is independent of
the row, so all rotation orbits have the same symmetric identities.
-/

set_option autoImplicit false
noncomputable section
open UpperHalfPlane Set
namespace Fill.Surface.Rankin
open Rows

def rot (v : Row) : Row := (-v.2,v.1+v.2)

def rotate : Row ≃ Row :=
  ⟨rot,fun v => (v.1+v.2,-v.1),by intro v; ext <;> simp [rot],
    by intro v; ext <;> simp [rot]⟩

@[simp] lemma hex_rot (v : Row) : hexForm (rot v) = hexForm v := by
  simp only [hexForm,rot]
  push_cast
  ring

@[simp] lemma rot_ne_zero {v : Row} (h : v ≠ 0) : rot v ≠ 0 :=
  fun he => h (rotate.injective (show rotate v = rotate 0 from he))

def shape (z : ℍ) : ℝ := (z.re^2-z.re+1+z.im^2) / z.im

def raw (z : ℍ) (v : Row) : ℝ :=
  ((v.1 : ℝ)*z.re + v.2)^2 + ((v.1 : ℝ)*z.im)^2

def len (z : ℍ) (v : Row) : ℝ := raw z v / (z.im * hexForm v)

lemma hex_pos {v : Row} (hv : v ≠ 0) : 0 < hexForm v := by
  rw [hexForm_cast]
  exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hv)

lemma raw_pos (z : ℍ) {v : Row} (hv : v ≠ 0) : 0 < raw z v := by
  by_cases hc : v.1 = 0
  · have hd : v.2 ≠ 0 := fun h => hv (Prod.ext hc h)
    simp [raw,hc]
    positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hc) z.im_pos.ne'))

lemma len_pos (z : ℍ) {v : Row} (hv : v ≠ 0) : 0 < len z v :=
  div_pos (raw_pos z hv) (mul_pos z.im_pos (hex_pos hv))

lemma kernel_raw (z : ℍ) (v : Row) : kernel z v = z.im^2 / (raw z v)^2 := by
  simp [kernel,Complex.normSq_apply,raw,pow_two]

lemma normalized (z : ℍ) {v : Row} (hv : v ≠ 0) :
    kernel z v = 1/(len z v)^2 * hexTerm v := by
  have hq := hex_pos hv
  have hy := z.im_pos
  have hr := raw_pos z hv
  rw [kernel_raw,len,hexTerm]
  field_simp

lemma shape_pos (z : ℍ) : 0 < shape z := by
  apply div_pos _ z.im_pos
  nlinarith [sq_nonneg (2*z.re-1),sq_nonneg z.im]

set_option maxHeartbeats 600000 in
theorem triple (z : ℍ) {v : Row} (hv : v ≠ 0) :
    Triple (shape z) (len z v) (len z (rot v)) (len z (rot (rot v))) := by
  have hq := hex_pos hv
  have hy := z.im_pos
  refine ⟨shape_pos z,len_pos z hv,len_pos z (rot_ne_zero hv),
    len_pos z (rot_ne_zero (rot_ne_zero hv)),?_,?_⟩
  all_goals
    simp only [shape,len,hex_rot]
    field_simp
    simp only [raw,rot,hexForm]
    push_cast
    ring

def orbitSum (z : ℍ) (v : Row) :=
  kernel z v + kernel z (rot v) + kernel z (rot (rot v))

lemma orbit_normalized (z : ℍ) {v : Row} (hv : v ≠ 0) :
    orbitSum z v =
      (1/(len z v)^2 + 1/(len z (rot v))^2 + 1/(len z (rot (rot v)))^2) * hexTerm v := by
  rw [orbitSum, normalized z hv, normalized z (rot_ne_zero hv),
    normalized z (rot_ne_zero (rot_ne_zero hv))]
  simp only [hexTerm,hex_rot,add_mul]

lemma short_product (z : ℍ) {v : Row} (hv : v ∈ shell 1) :
    len z v * len z (rot v) * len z (rot (rot v)) =
      (z.re^2+z.im^2)*((1-z.re)^2+z.im^2) / z.im^3 := by
  rw [shell_one] at hv
  simp only [mem_insert_iff,mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [len,rot,raw,hexForm] <;> ring

lemma short_le (z : ℍ) (hx : z.re ∈ Icc (0 : ℝ) 1) (hy : 1/2 ≤ z.im)
    {v : Row} (hv : v ∈ shell 1) :
    len z v * len z (rot v) * len z (rot (rot v)) ≤ shape z := by
  rw [short_product z hv,shape]
  have hy0 := z.im_pos
  have h1 := hx.1
  have h2 := sub_nonneg.mpr hx.2
  have h3 : 0 ≤ z.im^2-z.re*(1-z.re) := by nlinarith [sq_nonneg (2*z.re-1)]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg h1 h2) h3]

end Fill.Surface.Rankin
