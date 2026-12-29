import AtlasDisk
set_option autoImplicit false
noncomputable section
open Real Set Metric UpperHalfPlane Filter Topology
namespace Fill.Surface

/-- The cusp coordinate, written on the ambient complex plane for differentiation. -/
def qmap (N : ℕ) (z : ℂ) := Complex.exp (Complex.I * (A N : ℂ) * z)

/-- Lift the disk chart of the filled metric to the upper half-plane. -/
def diskLift (N : ℕ) (f : ℂ → ℂ) := f ∘ qmap N

/-- Logarithm of the ratio of the punctured to the filled density. -/
def logRatio (N : ℕ) (f : ℂ → ℂ) (z : ℍ) :=
  Real.log ((1 / z.im) / Disc.pullback (diskLift N f) z)

variable {N : ℕ} {f : ℂ → ℂ} {F : X → ℝ}

theorem qmap_mem (hn : 0 < N) (z : ℍ) : qmap N z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right]
  change ‖qcoord N z‖ < 1
  rw [q_norm, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos (A_pos hn) z.im_pos)

theorem qmap_deriv (N : ℕ) (z : ℂ) :
    HasDerivAt (qmap N) (qmap N z * (Complex.I * (A N : ℂ))) z := by
  have h := ((hasDerivAt_id' z).const_mul (Complex.I * (A N : ℂ))).cexp
  rw [mul_one] at h
  exact h

theorem qmap_deriv_norm (hn : 0 < N) (z : ℍ) :
    ‖deriv (qmap N) z‖ = A N * ‖qcoord N z‖ := by
  rw [(qmap_deriv N z).deriv, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_of_nonneg (A_pos hn).le, one_mul, mul_comm]
  rfl

theorem diskLift_analytic (hn : 0 < N) (hf : Disc.Immersion f) (z : ℍ) :
    AnalyticAt ℂ (diskLift N f) (z : ℂ) := by
  have hq : Differentiable ℂ (qmap N) := fun w => (qmap_deriv _ w).differentiableAt
  exact (hf.hol.analyticOnNhd isOpen_ball _ (qmap_mem hn z)).comp (hq.analyticAt _)

theorem diskLift_deriv (hn : 0 < N) (hf : Disc.Immersion f) (z : ℍ) :
    deriv (diskLift N f) z = deriv f (qcoord N z) * deriv (qmap N) z :=
  ((hf.hol.differentiableAt (isOpen_ball.mem_nhds (qmap_mem hn z))).hasDerivAt.comp
    (z : ℂ) (qmap_deriv N z).differentiableAt.hasDerivAt).deriv

theorem diskLift_unramified (hn : 0 < N) (hf : Disc.Immersion f) (z : ℍ) :
    deriv (diskLift N f) z ≠ 0 := by
  rw [diskLift_deriv hn hf]
  apply mul_ne_zero (hf.unramified _ (qmap_mem hn z))
  apply norm_pos_iff.mp
  rw [qmap_deriv_norm hn, q_norm]
  exact mul_pos (A_pos hn) (Real.exp_pos _)

theorem diskLift_pullback (hn : 0 < N) (hf : Disc.Immersion f) (z : ℍ) :
    Disc.pullback (diskLift N f) z =
      Disc.pullback f (qcoord N z) * A N * ‖qcoord N z‖ := by
  rw [Disc.pullback, Disc.pullback, diskLift_deriv hn hf, norm_mul, qmap_deriv_norm hn]
  change 2 * (‖deriv f (qcoord N z)‖ * (A N * ‖qcoord N z‖)) / (1 - ‖f (qcoord N z)‖ ^ 2) = _
  ring

theorem diskLift_positive (hn : 0 < N) (hf : Disc.Immersion f) (z : ℍ) :
    0 < Disc.pullback (diskLift N f) z := by
  rw [diskLift_pullback hn hf, q_norm]
  exact mul_pos (mul_pos (hf.positive (qmap_mem hn z)) (A_pos hn)) (Real.exp_pos _)

theorem logRatio_density (hn : 0 < N) (hf : Disc.Immersion f) (z : ℍ) :
    Real.exp (-logRatio N f z) / z.im = Disc.pullback (diskLift N f) z := by
  have hy := z.im_pos
  have hd := diskLift_positive hn hf z
  rw [logRatio, Real.exp_neg, Real.exp_log (div_pos (one_div_pos.mpr hy) hd)]
  field_simp

theorem logRatio_extension (hn : 0 < N) (hf : Disc.Immersion f)
    (he : ∀ z : ℍ, F (pr z) = logRatio N f z) :
    ∃ σ, Disc.Developing σ ∧ ∀ z : ℍ,
      Real.exp (-F (pr z)) / z.im = σ (qcoord N z) * A N * ‖qcoord N z‖ := by
  refine ⟨Disc.pullback f, hf.developing, fun z => ?_⟩
  rw [he, logRatio_density hn hf, diskLift_pullback hn hf]

theorem diskLift_local (hn : 0 < N) (hf : Disc.Immersion f)
    (he : ∀ z : ℍ, F (pr z) = logRatio N f z) (z : ℍ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (z : ℂ) ∧ ‖g z‖ < 1 ∧ deriv g (z : ℂ) ≠ 0 ∧
      ∀ᶠ w : ℍ in 𝓝 z, Real.exp (-F (pr w)) / w.im = 2 * ‖deriv g (w : ℂ)‖ / (1 - ‖g w‖ ^ 2) := by
  refine ⟨diskLift N f, diskLift_analytic hn hf z, hf.image (qmap_mem hn z),
    diskLift_unramified hn hf z, Eventually.of_forall fun w => ?_⟩
  rw [he, logRatio_density hn hf]
  rfl

/-- The log density ratio descends to the full modular quotient. -/
def ModularDisk (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ (g : G) (z : ℍ), logRatio N f (g • z) = logRatio N f z

def ratioOnBase (hm : ModularDisk N f) : X → ℝ :=
  Quotient.lift (logRatio N f) (by
    intro z w h
    obtain ⟨g, rfl⟩ := h
    exact hm g w)

theorem ratioOnBase_pr (hm : ModularDisk N f) (z : ℍ) :
    ratioOnBase hm (pr z) = logRatio N f z := rfl

end Fill.Surface
