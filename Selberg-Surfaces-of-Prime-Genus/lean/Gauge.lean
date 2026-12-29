import Orbifold
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix ModularGroup Rows
open scoped MatrixGroups ContDiff
namespace Surface

def A (N : ℕ) := 2 * π * (N:ℝ)⁻¹
theorem A_pos {N : ℕ} (hn : 0 < N) : 0 < A N := by unfold A; positivity
def gauge (N : ℕ) (p : X) := A N * Real.sqrt (base p)
theorem gauge_cont (N : ℕ) : Continuous (gauge N) :=
  continuous_const.mul base_cont.sqrt
theorem gauge_pos {N : ℕ} (hn : 0 < N) (p : X) : 0 < gauge N p :=
  mul_pos (A_pos hn) (Real.sqrt_pos.mpr (by linarith [floor_bound p]))

theorem gauge_sq (N : ℕ) (p : X) : gauge N p ^ 2 = A N ^ 2 * base p := by
  rw [gauge,mul_pow,Real.sq_sqrt (by linarith [floor_bound p] : 0 ≤ base p)]

theorem compact_gauge {N : ℕ} (hn : 0 < N) (r : ℝ) :
    IsCompact {p | gauge N p ≤ r} := by
  apply (compact_base ((r/A N)^2)).of_isClosed_subset
    (isClosed_le (gauge_cont N) continuous_const)
  intro p hp
  have he : Real.sqrt (base p) ≤ r/A N :=
    (le_div_iff₀ (A_pos hn)).mpr (by rw [mul_comm]; exact hp)
  have hv := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (by linarith [floor_bound p] : 0 ≤ base p)] at hv
  exact hv

def horiz (z : ℍ) (t : ℝ) : ℍ := point (z.re+z.im*t) z.im z.im_pos
def vert (z : ℍ) (t : ℝ) : ℍ :=
  if h : 0 < z.im+z.im*t then point z.re (z.im+z.im*t) h else z

@[simp] theorem horiz_zero (z : ℍ) : horiz z 0 = z := by
  simp [horiz,point]
  rfl
@[simp] theorem vert_zero (z : ℍ) : vert z 0 = z := by
  simp [vert,point,z.im_pos]
  rfl

def axes (p : X) : Axes p where
  x t := pr (horiz (rep p) t)
  y t := pr (vert (rep p) t)
  x0 := by simp [section_eq]
  y0 := by simp [section_eq]

theorem local_height (p : X) : ∀ᶠ t : ℝ in 𝓝 0, 1/2 < (rep p).im+(rep p).im*t := by
  have h : Continuous (fun t : ℝ => (rep p).im+(rep p).im*t) := by fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simpa using height (good p)))

def orbital (N : ℕ) (p : X) :
    Orbit (axes p) (gauge N) (A N * (rep p).im) := by
  refine asOrbit (x := (rep p).re) (height (good p)).le ?_ ?_
  · refine Eventually.of_forall fun t => ?_
    change gauge N (pr (horiz (rep p) t)) ^ 2 = _
    rw [gauge_sq,at_pr,represented _ (show 1/2 ≤ (horiz (rep p) t).im from
      (height (good p)).le)]
    rfl
  · filter_upwards [local_height p] with t ht
    change gauge N (pr (vert (rep p) t)) ^ 2 = _
    have hy : 0 < (rep p).im+(rep p).im*t := by linarith
    let z := point (rep p).re ((rep p).im+(rep p).im*t) hy
    have he : vert (rep p) t = z := by simp [vert,hy,z]
    rw [gauge_sq,at_pr,he,represented z ht.le]
    rfl

end Surface
end Fill

