import CuspTransfer
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.NumberTheory.Modular
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill


open UpperHalfPlane Matrix Metric
open scoped MatrixGroups ComplexConjugate
namespace Disc

def move (a z : ℂ) : ℂ := (a+z)/(1+conj a*z)

theorem move_data {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1+conj a*z ≠ 0 ∧ ‖move a z‖ < 1 := by
  have h : ‖a+z‖ < ‖1+conj a*z‖ := by
    have hk : ‖1+conj a*z‖^2 - ‖a+z‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
        Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
        Complex.conj_re,Complex.conj_im]
      ring
    have h1 : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
    have h2 : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    nlinarith [mul_pos h1 h2,norm_nonneg (a+z),norm_nonneg (1+conj a*z)]
  have hp := (norm_nonneg _).trans_lt h
  exact ⟨norm_pos_iff.mp hp, by rw [move,norm_div,div_lt_one hp]; exact h⟩

theorem move_deriv (a : ℂ) :
    HasDerivAt (move a) ((1-‖a‖^2:ℝ):ℂ) 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).const_add a).div
    (((hasDerivAt_id' (0:ℂ)).const_mul (conj a)).const_add 1) (by simp)
  simp [Pi.div_def,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  exact h

/-- Apply Schwarz's lemma after moving a to zero in the source chart.
The target chart is centered at the image. -/
theorem pick {a : ℂ} (ha : ‖a‖ < 1) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) (ball 0 1))
    (hf : f a = 0) : 2 * ‖deriv f a‖ ≤ 2 / (1-‖a‖^2) := by
  have H : MapsTo (move a) (ball 0 1) (ball 0 1) := by
    intro z hz
    simpa [mem_ball] using (move_data ha (by simpa [mem_ball] using hz : ‖z‖ < 1)).2
  have hd' : DifferentiableOn ℂ (move a) (ball 0 1) := by
    intro z hz
    have h := (move_data ha (by simpa [mem_ball] using hz : ‖z‖ < 1)).1
    exact (((hasDerivAt_id' z).const_add a).div
      (((hasDerivAt_id' z).const_mul (conj a)).const_add 1) h).differentiableAt.differentiableWithinAt
  have h0 : move a 0 = a := by simp [move]
  have hmaps : MapsTo (f ∘ move a) (ball 0 1) (closedBall ((f ∘ move a) 0) 1) := by
    rw [Function.comp_apply,h0,hf]
    exact (hm.comp H).mono_right ball_subset_closedBall
  have h := Complex.norm_deriv_le_one_of_mapsTo_ball (hd.comp hd' H) hmaps (by norm_num)
  have he := (hd.differentiableAt (isOpen_ball.mem_nhds
    (show move a 0 ∈ ball (0:ℂ) 1 by simpa [mem_ball,h0]))).hasDerivAt.comp 0 (move_deriv a)
  have hpos : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  rw [he.deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,h0] at h
  rw [le_div_iff₀ hpos,mul_assoc]
  linarith

structure Developing (σ : ℂ → ℝ) : Prop where
  cont : ContinuousOn σ (ball 0 1)
  pos : ∀ z, ‖z‖ < 1 → 0 < σ z
  localMap : ∀ z, ‖z‖ < 1 → ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) ∧
      f z = 0 ∧ σ z = 2 * ‖deriv f z‖

theorem controls {σ : ℂ → ℝ} (hs : Developing σ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ ≤ r → c ≤ σ z ∧ σ z ≤ 2/(1-‖z‖^2) := by
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr'
  obtain ⟨b,hb,le⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMinOn
    ⟨0,mem_closedBall_self hr.le⟩ (hs.cont.mono hsub)
  refine ⟨σ b,hs.pos b (by simpa [mem_ball] using hsub hb),?_⟩
  intro z hz
  obtain ⟨f,hd,hm,hf,e⟩ := hs.localMap z (hz.trans_lt hr')
  exact ⟨le (by simpa [mem_closedBall]),e.trans_le (pick (hz.trans_lt hr') hd hm hf)⟩
end Disc
end Fill

