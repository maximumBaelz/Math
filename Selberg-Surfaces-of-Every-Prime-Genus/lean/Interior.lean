import InteriorDisk

/-! A uniform gradient estimate for bounded eigenfunctions at i. -/
set_option autoImplicit false
noncomputable section
open Real Set UpperHalfPlane
open scoped Laplacian ContDiff
namespace Fill.Lift.Slash

namespace Interior

lemma disk_subset : disk ⊆ H := fun _ hx =>
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (height hx)

/-- On this disk the height is at least one half, so a bound B on
the eigenfunction gives a Euclidean Laplacian bound of 4 |μ| B. -/
lemma eigen_bound {f : Form} {μ B : ℝ} (he : eigen f μ)
    (hb : ∀ z : ℍ, ‖f z‖ ≤ B) (x : ℂ) (hx : x ∈ disk) :
    ‖(Δ f) x‖ ≤ 4 * |μ| * B := by
  let z : ℍ := ⟨x, disk_subset hx⟩
  have h := congrArg norm (he z)
  rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le,
    norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hy : (1:ℝ)/2 ≤ z.im := height hx
  calc
    ‖(Δ f) x‖ ≤ (4 * z.im^2) * ‖(Δ f) z‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)
    _ = 4 * |μ| * ‖f z‖ := by rw [mul_assoc, h, mul_assoc]
    _ ≤ 4 * |μ| * B := mul_le_mul_of_nonneg_left (hb z) (by positivity)

end Interior

/-- The argument works for every real eigenvalue. -/
theorem gradientAtI (μ : ℝ) : GradientAtI μ := by
  refine ⟨9 + 4 * |μ|, by positivity, ?_⟩
  intro f B hf he hb
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb UpperHalfPlane.I)
  have hd (x : ℂ) (hx : x ∈ Interior.disk) : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (openH.mem_nhds (Interior.disk_subset hx))).of_le (by simp)
  rw [UpperHalfPlane.coe_I, add_mul]
  exact Interior.derivative_bound hB (by positivity) hd
    (fun x hx => hb ⟨x, Interior.disk_subset hx⟩) (Interior.eigen_bound he hb)

end Fill.Lift.Slash
