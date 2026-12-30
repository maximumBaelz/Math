import Barrier
import Jets
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

/-! Comparison for the actual radial variable T = (2π/N)√E. -/
variable {X : Type*} [TopologicalSpace X]

theorem h_mono : MonotoneOn h (Ioi 0) := by
  apply mono_pos
  intro x hx
  refine ⟨_, h_deriv hx, ?_⟩
  have hs := sinh_pos_iff.mpr hx
  unfold d
  field_simp
  linarith [lin_aux hx.le]

theorem cap_deriv (L s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cap L s) (d t + L*slope t) t :=
  (h_deriv ht).fun_add ((bump_deriv s ht).const_mul L)

theorem cap_second (L : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => d x + L*slope x) (dd t - L*bend t) t := by
  simpa only [mul_neg, sub_eq_add_neg] using
    (d_deriv ht).fun_add ((slope_deriv ht).const_mul L)

theorem radial_lap {j : Data} {t e : ℝ} (ht : 0 < t)
    (he : j.grad + j.lap*t = t^2) (hg : j.grad = (1-e)*t^2)
    (u v : ℝ) : (j.post u v).lap = radial t e u v := by
  have hl : j.lap = e*t := by
    apply mul_right_cancel₀ ht.ne'
    linarith
  rw [Data.post_lap, hg, hl, radial]
  ring

/-- A positive comparison field, proper on the quotient. A common chart
witnesses the curvature equation for F and the eigenfunction equation for T².
Y is the identity cusp height in the same normalization as T. -/
structure Model (F T Y : X → ℝ) (a C : ℝ) : Prop where
  apos : 0 < a
  cb : 1 ≤ C
  fc : Continuous F
  tc : Continuous T
  tp : ∀ x, 0 < T x
  yp : ∀ x, 0 < Y x
  yt : ∀ x, Y x ≤ T x
  proper : ∀ r, IsCompact {x | T x ≤ r}
  cusp : ∀ x, (T x - Y x) * T x ≤ C*a^2
  schwarz : ∀ x, h (Y x) ≤ F x
  regular : ∃ M, ∀ x, F x ≤ h (Y x) + M
  jets : ∀ x, ∃ (c : Axes x) (i j : Data) (e : ℝ),
    ChartJet c F i ∧ ChartJet c T j ∧ i.lap = b (F x) ∧
    j.grad + j.lap*T x = T x^2 ∧ j.grad = (1-e)*T x^2 ∧
    0 ≤ e ∧ e ≤ 1 ∧ e*T x^3 ≤ C*a^3

variable {F T Y : X → ℝ} {a C : ℝ}

theorem Model.lower (m : Model F T Y a C) : ∀ p, h (T p) ≤ F p := by
  have ch : Continuous (h ∘ T) :=
    continuous_iff_continuousAt.mpr fun p => (h_deriv (m.tp p)).continuousAt.comp m.tc.continuousAt
  refine global_compare (h ∘ T) F ch m.fc ?_ ?_
  · intro δ hδ
    refine ⟨_, m.proper (C*a^2/δ), ?_⟩
    intro p hp
    change T p ≤ C*a^2/δ
    apply (le_div_iff₀ hδ).mpr
    have hl := h_lip (m.yp p) (m.yt p)
    change δ ≤ h (T p) - F p at hp
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith [m.schwarz p] : δ ≤ T p - Y p)
      (m.tp p).le).trans (m.cusp p)
  · intro p hm
    obtain ⟨c,i,j,e,hf,ht,hi,hj,hg,he,_,_⟩ := m.jets p
    have h0 := m.tp p
    have hpost := ht.post (g := h) (r := d)
      (by filter_upwards [lt_mem_nhds h0] with x hx using h_deriv hx) (d_deriv h0)
    have test := hpost.compare hf hm
    rw [radial_lap h0 hj hg, lower_op h0, hi] at test
    apply b_mono.le_iff_le.mp
    exact (le_add_of_nonneg_right (mul_nonneg he (err_nonneg h0))).trans test

def k (C a : ℝ) := 32*C*a^3
def shift (C a : ℝ) := 16*C*a

theorem local_err {e t : ℝ} (ha : 0 < a) (hc : 1 ≤ C) (ht : 0 < t)
    (_he : 0 ≤ e) (he1 : e ≤ 1) (hdec : e*t^3 ≤ C*a^3) :
    e*t ≤ shift C a / 16 := by
  unfold shift
  rcases le_total t a with h | h
  · nlinarith
  · apply (mul_le_mul_iff_left₀ (show 0 < t^2 by positivity)).mp
    have h2 : a^2 ≤ t^2 := by gcongr
    have pc : 0 < C := by linarith
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ C*a by positivity)]

theorem Model.upper (m : Model F T Y a C)
    (hk : k C a ≤ 1/4) (hs : shift C a ≤ 1) :
    ∀ p, F p ≤ cap (k C a) (shift C a) (T p) := by
  let L := k C a
  let s := shift C a
  have hC : 0 < C := by linarith [m.cb]
  have ha := m.apos
  have hL : 0 < L := by unfold L k; positivity
  have hs0 : 0 < s := by unfold s shift; positivity
  have ch : Continuous (cap L s ∘ T) :=
    continuous_iff_continuousAt.mpr fun p =>
      (cap_deriv L s (m.tp p)).continuousAt.comp m.tc.continuousAt
  refine global_compare F (cap L s ∘ T) m.fc ch ?_ ?_
  · intro δ hδ
    obtain ⟨M,hM⟩ := m.regular
    refine ⟨_, m.proper (M/L), ?_⟩
    intro p hp
    change T p ≤ M/L
    apply (le_div_iff₀ hL).mpr
    have h0 := m.tp p
    change δ ≤ F p - (h (T p) + L*bump s (T p)) at hp
    have h1 : T p ≤ bump s (T p) := by
      unfold bump
      linarith [show 0 < T p/(1+T p) by positivity]
    have h2 := h_mono (m.yp p) h0 (m.yt p)
    linarith [hM p, mul_le_mul_of_nonneg_left h1 hL.le]
  · intro p hm
    obtain ⟨c,i,j,e,hf,ht,hi,hj,hg,he,he1,hdec⟩ := m.jets p
    have h0 := m.tp p
    have hpost := ht.post (g := cap L s) (r := fun x => d x + L*slope x)
      (by filter_upwards [lt_mem_nhds h0] with x hx using cap_deriv L s hx)
      (cap_second L h0)
    have test := hf.compare hpost hm
    rw [radial_lap h0 hj hg, hi] at test
    apply b_mono.le_iff_le.mp
    apply test.trans
    exact cap_op h0 he he1 hL.le hk hs0.le hs (by unfold L k; linarith)
      (local_err m.apos m.cb h0 he he1 hdec)

end Fill

