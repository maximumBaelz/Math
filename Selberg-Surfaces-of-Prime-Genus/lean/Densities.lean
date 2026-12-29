import Gauge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix ModularGroup Rows
open scoped MatrixGroups ContDiff
namespace Surface

def qcoord (N : ℕ) (z : ℍ) := Complex.exp (Complex.I * (A N:ℂ) * z)
theorem q_norm (N : ℕ) (z : ℍ) : ‖qcoord N z‖ = Real.exp (-(A N * z.im)) := by
  rw [qcoord,Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

def relativeX (F : X → ℝ) (p : X) (t : ℝ) := -F ((axes p).x t)
def relativeY (F : X → ℝ) (p : X) (t : ℝ) :=
  -Real.log (1+t) - F ((axes p).y t)

/-- The two relative functions are the log densities of the filled metric
in coordinates scaled by the height at the base point. -/
structure Uniformized (N : ℕ) (F : X → ℝ) : Prop where
  continuous : Continuous F
  horizontal : ∀ p, ContDiffAt ℝ 2 (relativeX F p) 0
  vertical : ∀ p, ContDiffAt ℝ 2 (relativeY F p) 0
  curvature : ∀ p, deriv (deriv (relativeX F p)) 0 + deriv (deriv (relativeY F p)) 0 =
      Real.exp (2*(-F p))
  extension : ∃ σ, Disc.Developing σ ∧
    ∀ z : ℍ, Real.exp (-F (pr z)) / z.im = σ (qcoord N z) * A N * ‖qcoord N z‖

theorem classical_jet {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    Jet f (deriv f 0) (deriv (deriv f) 0) := by
  refine ⟨?_,(hf.differentiableAt (by norm_num)).hasDerivAt,?_⟩
  · filter_upwards [hf.eventually (by decide)] with x hx
    exact hx.differentiableAt (by norm_num)
  · have h : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
    exact (h.differentiableAt (by norm_num)).hasDerivAt

theorem log_jet : Jet (fun t : ℝ => -Real.log (1+t)) (-1) 1 := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => -Real.log (1+x))
      (-(1+t)⁻¹) t := by
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
    have hh := ((hasDerivAt_id' t).const_add 1).log (show 1+t ≠ 0 by linarith)
    simpa only [one_div, Pi.neg_def] using hh.neg
  refine ⟨h.mono fun _ ht => ht.differentiableAt,by simpa using h.self_of_nhds,?_⟩
  have hi := (((hasDerivAt_id' (0:ℝ)).const_add 1).fun_inv (by simp)).neg
  have e : HasDerivAt (fun t : ℝ => -(1+t)⁻¹) 1 0 := by simpa [Pi.neg_def] using hi
  exact e.congr_of_eventuallyEq (h.mono fun _ ht => ht.deriv)

def punctured : Density where
  val := 0
  dx _ := 0
  dy t := -Real.log (1+t)
  x0 := rfl
  y0 := by simp
  data := ⟨0,-1,0,1⟩
  jx := by
    refine ⟨Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,?_⟩
    simpa using hasDerivAt_const (0:ℝ) (0:ℝ)
  jy := log_jet
  lap := by simp [Data.lap]

variable {N : ℕ} {F : X → ℝ}

def curved (h : Uniformized N F) (p : X) : Curvature (axes p) F where
  punctured := punctured
  filled := {
    val := -F p
    dx := relativeX F p
    dy := relativeY F p
    x0 := by simp [relativeX,(axes p).x0]
    y0 := by simp [relativeY,(axes p).y0]
    data := ⟨deriv (relativeX F p) 0,deriv (relativeY F p) 0,
      deriv (deriv (relativeX F p)) 0,deriv (deriv (relativeY F p)) 0⟩
    jx := classical_jet (h.horizontal p)
    jy := classical_jet (h.vertical p)
    lap := h.curvature p }
  alongX := Eventually.of_forall fun t => by simp [relativeX,punctured]
  alongY := Eventually.of_forall fun t => by simp [relativeY,punctured]
  normalized := rfl

theorem disk_estimate (hn : 0 < N) (h : Uniformized N F) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : X, ∃ σ : ℝ, let Y := A N * (rep p).im
      c ≤ σ ∧ σ ≤ 2/(1-Real.exp (-2*Y)) ∧ Real.exp (-F p) = σ*Y*Real.exp (-Y) := by
  obtain ⟨σ,hd,he⟩ := h.extension
  have ha := A_pos hn
  obtain ⟨c,hc,hb⟩ := Disc.controls hd (Real.exp_pos (-(A N/2)))
    (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨c,hc,fun p => ⟨σ (qcoord N (rep p)),?_⟩⟩
  have ht := mul_lt_mul_of_pos_left (height (good p)) ha
  have hx := hb (qcoord N (rep p)) (by rw [q_norm, Real.exp_le_exp]; linarith)
  have he' := he (rep p)
  rw [q_norm, section_eq, div_eq_iff (rep p).im_pos.ne'] at he'
  rw [q_norm,← Real.exp_nat_mul] at hx
  push_cast at hx
  rw [show 2 * -(A N * (rep p).im) = -2*(A N * (rep p).im) by ring] at hx
  exact ⟨hx.1,hx.2,by rw [he']; ring⟩

def buildLevel (hn : 0 < N) (h : Uniformized N F) : Level N constant F where
  x p := (rep p).re
  y p := (rep p).im
  T := gauge N
  yr p := (height (good p)).le
  tp := gauge_pos hn
  scaled p := by
    rw [gauge_sq,series_rep,series_eq _ (height (good p)).le]
    rfl
  rankin := by
    have e : (fun p : X => eisenstein (rep p).re (rep p).im) = base := by
      funext p
      rw [series_rep,series_eq _ (height (good p)).le]
    rw [e,evaluation]
    exact least
  fc := h.continuous
  tc := gauge_cont _
  proper := compact_gauge hn
  disk := disk_estimate hn h
  charts p := ⟨axes p, ⟨curved h p⟩, ⟨orbital N p⟩⟩

end Surface
end Fill

