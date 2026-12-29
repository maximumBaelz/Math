import MetricBounds
import Mathlib.Analysis.Asymptotics.Defs
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open Asymptotics

def loss (C r : ℝ) := 64*C*(16*C+2*r)
def poly (B D a : ℝ) := B*a^2 + D*a^4
def remainder (B D : ℝ) := D + 2*(B+D)^2

theorem cap_bound {C a r : ℝ} (hc : 0 ≤ C) (ha : 0 < a) (hr : 0 < r) :
    2*cap (k C a) (shift C a) (r*a) ≤ poly (r^2/3) (loss C r) a := by
  have he : r*a/(1+r*a) ≤ r*a := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (r*a)]
  have hb : bump (shift C a) (r*a) ≤ shift C a+2*(r*a) := by unfold bump; linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ k C a by unfold k; positivity)
  unfold cap poly loss
  unfold k shift at *
  linarith [h_quadratic (mul_pos hr ha)]

theorem exp_poly {B D a : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ D) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hu : poly B D a ≤ 1/2) :
    Real.exp (poly B D a) ≤ 1+B*a^2+remainder B D*a^4 := by
  let u := poly B D a
  have hu0 : 0 ≤ u := by unfold u poly; positivity
  have hu1 : u ≤ 1/2 := hu
  have h4 : a^4 ≤ a^2 := pow_le_pow_of_le_one ha ha1 (by norm_num)
  have hm : u ≤ (B+D)*a^2 := by
    unfold u poly
    linarith [mul_le_mul_of_nonneg_left h4 hd]
  have hm2 := pow_le_pow_left₀ hu0 hm 2
  calc
    _ ≤ 1/(1-u) := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith)
    _ ≤ 1+u+2*u^2 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]
    _ ≤ 1+u+2*((B+D)*a^2)^2 := by linarith
    _ = _ := by unfold u poly remainder; ring

def C₀ := inflation K
theorem C₀_pos : 0 < C₀ := by unfold C₀ inflation; nlinarith [K_ge]
def D₀ (L : ℝ) := loss C₀ (radius L)

variable {X : Type*} [TopologicalSpace X] {L : ℝ} {N : ℕ} {F : X → ℝ}

theorem metric_upper (g : Level N L F) (hn : 7 ≤ N) (hL : 0 < L)
    (hk : k C₀ (N:ℝ)⁻¹ ≤ 1/4) (hs : shift C₀ (N:ℝ)⁻¹ ≤ 1)
    (hu : poly (45*L) (D₀ L) (N:ℝ)⁻¹ ≤ 1/2) :
    metric F ≤ 1+45*L/(N:ℝ)^2 + remainder (45*L) (D₀ L)*((N:ℝ)⁻¹)^4 := by
  obtain ⟨p,hp⟩ := (g.minimum hL).1
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have ha : 0 < (N:ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have h1 := (g.model hn).upper hk hs p
  rw [hp, div_eq_mul_inv] at h1
  have h2 := cap_bound C₀_pos.le ha (radius_pos hL)
  rw [radius_sq hL, show 135*L/3 = 45*L by ring] at h2
  have hd : 0 ≤ D₀ L := by
    have hr := radius_pos hL
    have hc := C₀_pos
    unfold D₀ loss
    positivity
  refine (metric_le F p).trans ?_
  apply le_trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans h2))
  rw [div_eq_mul_inv, ← inv_pow]
  exact exp_poly (by positivity) hd ha.le (inv_le_one_of_one_le₀ hn1) hu

theorem near_zero {f : ℝ → ℝ} {r : ℝ} (c : Continuous f) (hr : f 0 < r) :
    ∀ᶠ n : ℕ in atTop, f (n:ℝ)⁻¹ ≤ r := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [((c.tendsto 0).comp ha).eventually (gt_mem_nhds hr)] with n h using le_of_lt h

/-- For a family of levels on a common base, the constant in the fourth-order
error depends only on the lattice constant L, never on cusp chart bounds. -/
theorem sharp [Nonempty X] {f : ℕ → X → ℝ} (hL : 0 < L)
    (levels : ∀ n : ℕ, 7 ≤ n → Nonempty (Level n L (f n))) :
    (fun n : ℕ => metric (f n) - (1+45*L/(n:ℝ)^2)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)⁻¹)^4) := by
  refine IsBigO.of_bound (remainder (45*L) (D₀ L)) ?_
  have hk := near_zero (f := k C₀) (r := 1/4) (by unfold k; fun_prop) (by norm_num [k])
  have hs := near_zero (f := shift C₀) (r := 1) (by unfold shift; fun_prop) (by norm_num [shift])
  have hu := near_zero (f := poly (45*L) (D₀ L)) (r := 1/2)
    (by unfold poly; fun_prop) (by norm_num [poly])
  filter_upwards [eventually_ge_atTop 7, hk, hs, hu] with n hn hn1 hn2 hn3
  obtain ⟨g⟩ := levels n hn
  obtain ⟨hl,hm⟩ := metric_lower g hn hL
  have hup := metric_upper g hn hL hn1 hn2 hn3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hl.le.trans hm)),
      abs_of_nonneg (by positivity)]
  linarith

end Fill

