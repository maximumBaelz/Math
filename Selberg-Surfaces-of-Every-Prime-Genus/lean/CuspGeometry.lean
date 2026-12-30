import SeriesData
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

/-! Passage from cusp coordinates and differential data to a comparison model. -/
theorem disk_identity {y f σ : ℝ} (hy : 0 < y)
    (density : Real.exp (-f) = σ*y*Real.exp (-y)) :
    Real.exp (h y - f) = σ*(1-Real.exp (-2*y))/2 := by
  rw [sub_eq_add_neg, Real.exp_add, density, h,
      Real.exp_log (div_pos (sinh_pos_iff.mpr hy) hy), Real.sinh_eq]
  rw [show -2*y = -y + -y by ring, Real.exp_add]
  have hp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination σ * hp

theorem disk_bounds {a c y f σ : ℝ} (ha : 0 < a) (hc : 0 < c) (hy : a ≤ y)
    (low : c ≤ σ) (high : σ ≤ 2/(1-Real.exp (-2*y)))
    (density : Real.exp (-f) = σ*y*Real.exp (-y)) :
    h y ≤ f ∧ f ≤ h y + (-Real.log (c*(1-Real.exp (-2*a))/2)) := by
  have hy' := ha.trans_le hy
  have ha0 : 0 < 1-Real.exp (-2*a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have he : 1-Real.exp (-2*a) ≤ 1-Real.exp (-2*y) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
  have hv := disk_identity hy' density
  constructor
  · apply sub_nonpos.mp
    apply Real.exp_le_one_iff.mp
    rw [hv]
    linarith [(le_div_iff₀ (ha0.trans_le he)).mp high]
  · have eq : Real.log (c*(1-Real.exp (-2*a))/2) ≤ h y - f := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log (by positivity), hv]
      exact div_le_div_of_nonneg_right (mul_le_mul low he ha0.le (hc.trans_le low).le)
        (by norm_num)
    linarith

variable {X : Type*} {p : X}
def Data.diff (i j : Data) : Data := ⟨i.x-j.x, i.y-j.y, i.xx-j.xx, i.yy-j.yy⟩

/-- In two coordinate axes normalized at the base point, the Laplacian
of log density equals the squared density of a metric of curvature -1. -/
structure Density where
  val : ℝ
  dx : ℝ → ℝ
  dy : ℝ → ℝ
  x0 : dx 0 = val
  y0 : dy 0 = val
  data : Data
  jx : Jet dx data.x data.xx
  jy : Jet dy data.y data.yy
  lap : data.lap = Real.exp (2 * val)

structure Curvature (c : Axes p) (F : X → ℝ) where
  punctured : Density
  filled : Density
  alongX : (F ∘ c.x) =ᶠ[𝓝 (0:ℝ)] fun z => punctured.dx z - filled.dx z
  alongY : (F ∘ c.y) =ᶠ[𝓝 (0:ℝ)] fun z => punctured.dy z - filled.dy z
  normalized : punctured.val = 0

theorem Jet.change {f g : ℝ → ℝ} {u A : ℝ} (j : Jet f u A)
    (e : g =ᶠ[𝓝 (0:ℝ)] f) : Jet g u A := by
  refine ⟨?_, j.first.congr_of_eventuallyEq e, j.second.congr_of_eventuallyEq e.deriv⟩
  filter_upwards [j.near, eventually_eventually_nhds.mpr e] with t ht he
  exact ht.congr_of_eventuallyEq he

theorem Curvature.equation {c : Axes p} {F : X → ℝ} (r : Curvature c F) :
    ∃ i, ChartJet c F i ∧ i.lap = b (F p) := by
  have he : F p = r.punctured.val - r.filled.val := by
    simpa only [Function.comp_apply, c.x0, r.punctured.x0, r.filled.x0] using r.alongX.eq_of_nhds
  refine ⟨r.punctured.data.diff r.filled.data,
    ⟨(r.punctured.jx.sub r.filled.jx).change r.alongX,
      (r.punctured.jy.sub r.filled.jy).change r.alongY⟩, ?_⟩
  have diff (i j : Data) : (i.diff j).lap = i.lap - j.lap := by
    unfold Data.lap Data.diff
    ring
  rw [diff, r.punctured.lap, r.filled.lap, he, r.normalized, b]
  simp

variable [TopologicalSpace X]

/-- Analytic inputs at one level. T = 2π√E/N, Y = 2πy/N, a = 1/N.
The constant in the nonidentity tail must be uniform in the level. -/
structure Inputs (F T Y : X → ℝ) (a C : ℝ) : Prop where
  apos : 0 < a
  cb : 1 ≤ C
  fc : Continuous F
  tc : Continuous T
  tp : ∀ x, 0 < T x
  height : ∀ x, a ≤ Y x
  proper : ∀ r, IsCompact {x | T x ≤ r}
  tail : ∀ x, (T x^2-Y x^2)*Y x ≤ C*a^3
  disk : ∃ c : ℝ, 0 < c ∧ ∀ x, ∃ σ : ℝ, c ≤ σ ∧ σ ≤ 2/(1-Real.exp (-2*Y x)) ∧
    Real.exp (-F x) = σ*Y x*Real.exp (-Y x)
  charts : ∀ x, ∃ (c : Axes x) (j : Data),
    Nonempty (Curvature c F) ∧ ChartJet c T j ∧ Nonempty (Expansion (T x) (Y x) j)

variable {F T Y : X → ℝ} {a C : ℝ}

theorem Inputs.model (g : Inputs F T Y a C) : Model F T Y a (inflation C) := by
  obtain ⟨c,hc,hσ⟩ := g.disk
  have hd : ∀ x, h (Y x) ≤ F x ∧
      F x ≤ h (Y x) + (-Real.log (c*(1-Real.exp (-2*a))/2)) := by
    intro x
    obtain ⟨_,lo,hi,hf⟩ := hσ x
    exact disk_bounds g.apos hc (g.height x) lo hi hf
  refine ⟨g.apos, by unfold inflation; nlinarith [g.cb], g.fc, g.tc, g.tp,
    fun x => g.apos.trans_le (g.height x), ?_, g.proper, ?_, fun x => (hd x).1,
    ⟨_,fun x => (hd x).2⟩, ?_⟩
  · intro x
    obtain ⟨_,_,_,_,⟨e⟩⟩ := g.charts x
    exact (e.error g.apos g.cb (g.height x) (g.tp x) (g.tail x)).1
  · intro x
    obtain ⟨_,_,_,_,⟨e⟩⟩ := g.charts x
    exact (e.error g.apos g.cb (g.height x) (g.tp x) (g.tail x)).2.1
  · intro x
    obtain ⟨ax,j,⟨r⟩,hj,⟨e⟩⟩ := g.charts x
    obtain ⟨i,hi,hl⟩ := r.equation
    obtain ⟨_,_,v,hv⟩ := e.error g.apos g.cb (g.height x) (g.tp x) (g.tail x)
    exact ⟨ax,i,j,v,hi,hj,hl,e.eigen,hv⟩

end Fill

