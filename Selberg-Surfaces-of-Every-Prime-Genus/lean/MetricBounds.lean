import Orbit
import Variational
import Lattice
import Mathlib.Analysis.Real.Pi.Bounds
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

variable {X : Type*} [TopologicalSpace X]

/-- Representatives at a fixed level, with the classical minimum stated for
the unscaled primitive lattice series. No bound for the metric ratio is assumed. -/
structure Level (N : ℕ) (L : ℝ) (F : X → ℝ) where
  x : X → ℝ
  y : X → ℝ
  T : X → ℝ
  yr : ∀ p, 1/2 ≤ y p
  tp : ∀ p, 0 < T p
  scaled : ∀ p, T p ^ 2 = (2*π*(N:ℝ)⁻¹)^2 * eisenstein (x p) (y p)
  rankin : IsLeast (Set.range (fun p => eisenstein (x p) (y p))) (135*L/(4*π^2))
  fc : Continuous F
  tc : Continuous T
  proper : ∀ r, IsCompact {p | T p ≤ r}
  disk : ∃ c : ℝ, 0 < c ∧ ∀ p, ∃ σ : ℝ, let Y := 2*π*(N:ℝ)⁻¹*y p
    c ≤ σ ∧ σ ≤ 2/(1-Real.exp (-2*Y)) ∧ Real.exp (-F p) = σ*Y*Real.exp (-Y)
  charts : ∀ p, ∃ c : Axes p, Nonempty (Curvature c F) ∧
    Nonempty (Orbit c T (2*π*(N:ℝ)⁻¹*y p))

variable {N : ℕ} {L : ℝ} {F : X → ℝ}

theorem Level.model (g : Level N L F) (hn : 7 ≤ N) :
    Model F g.T (fun p => 2*π*(N:ℝ)⁻¹*g.y p) (N:ℝ)⁻¹ (inflation K) := by
  have hn0 : 0 < N := by omega
  have ha : 0 < (N:ℝ)⁻¹ := by positivity
  apply Inputs.model
  refine ⟨ha, K_ge, g.fc, g.tc, g.tp, ?_, g.proper,
    fun p => scaled_bound _ (g.yr p) ha (g.scaled p), g.disk, ?_⟩
  intro p
  have hp : 1 ≤ 2*π*g.y p := by nlinarith [g.yr p, Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right hp ha.le]
  intro p
  obtain ⟨c,hc,⟨o⟩⟩ := g.charts p
  obtain ⟨j,hj,he⟩ := o.expand g.tp
  exact ⟨c,j,hc,hj,he⟩

def radius (L : ℝ) := Real.sqrt (135*L)
theorem radius_sq (hL : 0 < L) : radius L ^ 2 = 135*L := Real.sq_sqrt (by positivity)
theorem radius_pos (hL : 0 < L) : 0 < radius L := by unfold radius; positivity

theorem Level.minimum (g : Level N L F) (hL : 0 < L) :
    IsLeast (Set.range g.T) (radius L / (N:ℝ)) := by
  have hp : 0 ≤ radius L / (N:ℝ) := div_nonneg (radius_pos hL).le (by positivity)
  have eq : (radius L / (N:ℝ))^2 = (2*π*(N:ℝ)⁻¹)^2 * (135*L/(4*π^2)) := by
    rw [div_pow, radius_sq hL, div_eq_mul_inv, ← inv_pow]
    have hpi := Real.pi_pos
    field_simp
    ring
  constructor
  · obtain ⟨p,hp'⟩ := g.rankin.1
    refine ⟨p, ?_⟩
    apply (sq_eq_sq₀ (g.tp p).le hp).mp
    rw [g.scaled, eq, show eisenstein (g.x p) (g.y p) = _ from hp']
  · rintro _ ⟨p,rfl⟩
    apply (sq_le_sq₀ hp (g.tp p).le).mp
    rw [eq, g.scaled]
    exact mul_le_mul_of_nonneg_left (g.rankin.2 ⟨p, rfl⟩) (sq_nonneg _)

variable [Nonempty X]

def factor (N : ℕ) (L : ℝ) :=
  (Real.sinh (radius L / (N:ℝ)) / (radius L / (N:ℝ)))^2

theorem metric_lower (g : Level N L F) (hn : 7 ≤ N) (hL : 0 < L) :
    1 + 45*L/(N:ℝ)^2 < factor N L ∧ factor N L ≤ metric F := by
  have hn0 : 0 < N := by omega
  have ht := div_pos (radius_pos hL) (show 0 < (N:ℝ) by positivity)
  rw [factor, ← exp_h ht]
  constructor
  · have he := strict_gain ht
    rw [div_pow, radius_sq hL] at he
    convert he using 1
    ring
  · apply le_ciInf
    intro p
    apply Real.exp_le_exp.mpr
    have hl := h_mono ht (g.tp p) ((g.minimum hL).2 ⟨p, rfl⟩)
    linarith [(g.model hn).lower p]

theorem theoremB {lam gap : ℝ} (g : Level N L F) (hn : 7 ≤ N) (hL : 0 < L)
    (v : Rayleigh F lam gap) :
    metric F * gap ≤ lam ∧ factor N L ≤ metric F ∧
    1 + 45*L/(N:ℝ)^2 < factor N L ∧
    (1/4 ≤ gap → 1/4 + 45*L/(4*(N:ℝ)^2) < lam) := by
  obtain ⟨lt,le⟩ := metric_lower g hn hL
  refine ⟨comparison v, le, lt, ?_⟩
  intro hg
  calc
    _ = (1+45*L/(N:ℝ)^2)*(1/4) := by ring
    _ < metric F * (1/4) := mul_lt_mul_of_pos_right (lt.trans_le le) (by norm_num)
    _ ≤ metric F * gap := mul_le_mul_of_nonneg_left hg (metric_nonneg F)
    _ ≤ lam := comparison v

end Fill

