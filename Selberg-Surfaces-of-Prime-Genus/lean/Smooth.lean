import Kernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

namespace Kernel

theorem smooth_sum {I : Type} {m a b : I → ℝ} (s : ℝ)
    (hm : Summable m) (hn : ∀ i, 0 ≤ m i) (ha : ∀ i, a i ∈ Icc (-2) 2)
    (hb : ∀ i, b i ∈ Icc 0 1) {G : ℝ → ℝ}
    (he : G =ᶠ[𝓝 0] fun t => ∑' i, m i * f s (a i) (b i) t) :
    ∃ v A, Jet G v A ∧ HasSum (fun i => m i * d1 s (a i) (b i) 0) v ∧
      HasSum (fun i => m i * d2 s (a i) (b i) 0) A := by
  obtain ⟨C,hC⟩ := bounds s
  let U := Ioo (-(1/4):ℝ) (1/4)
  have h0 : (0:ℝ) ∈ U := by unfold U; norm_num
  have hbox (i : I) (t : ℝ) (ht : t ∈ U) : (a i,b i,t) ∈ box :=
    ⟨ha i, hb i, ht.1.le, ht.2.le⟩
  let D (i : I) (t : ℝ) := m i * d1 s (a i) (b i) t
  let DD (i : I) (t : ℝ) := m i * d2 s (a i) (b i) t
  have h1 (i : I) (t : ℝ) (ht : t ∈ U) : ‖D i t‖ ≤ m i*C := by
    unfold D
    rw [norm_mul, Real.norm_of_nonneg (hn i)]
    exact mul_le_mul_of_nonneg_left (hC _ _ _ (hbox i t ht)).1 (hn i)
  have h2 (i : I) (t : ℝ) (ht : t ∈ U) : ‖DD i t‖ ≤ m i*C := by
    unfold DD
    rw [norm_mul, Real.norm_of_nonneg (hn i)]
    exact mul_le_mul_of_nonneg_left (hC _ _ _ (hbox i t ht)).2 (hn i)
  have hs : Summable fun i => m i * f s (a i) (b i) 0 := by simpa [f,u,q] using hm
  have hD : Summable fun i => D i 0 := .of_norm_bounded (hm.mul_right C) (fun i => h1 i 0 h0)
  have hDD : Summable fun i => DD i 0 := .of_norm_bounded (hm.mul_right C) (fun i => h2 i 0 h0)
  have hF (t : ℝ) (ht : t ∈ U) := hasDerivAt_tsum_of_isPreconnected
    (g := fun i t => m i * f s (a i) (b i) t) (g' := D)
    (hm.mul_right C) isOpen_Ioo isPreconnected_Ioo
    (fun i r hr => (df s (q_ne (hbox i r hr))).const_mul (m i)) h1 h0 hs ht
  have hFD := hasDerivAt_tsum_of_isPreconnected (g := D) (g' := DD)
    (hm.mul_right C) isOpen_Ioo isPreconnected_Ioo
    (fun i r hr => (ddf s (q_ne (hbox i r hr))).const_mul (m i)) h2 h0 hD h0
  have hU : U ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds h0
  refine ⟨_, _, ?_, hD.hasSum, hDD.hasSum⟩
  apply Jet.change _ he
  refine ⟨?_, hF 0 h0, hFD.congr_of_eventuallyEq ?_⟩
  · exact eventually_of_mem hU fun t ht => (hF t ht).differentiableAt
  · exact eventually_of_mem hU fun t ht => (hF t ht).deriv

end Kernel

theorem sqrt_jet {g : ℝ → ℝ} (hp : ∀ t, 0 < g t) {v A : ℝ}
    (h : Jet (fun t => g t ^ 2) v A) :
    ∃ r B, Jet g r B ∧ v = 2*g 0*r ∧ A = 2*r^2 + 2*g 0*B := by
  have hx := hp 0
  have he := sq_pos_of_pos hx
  have hn : ∀ᶠ t in 𝓝 (g 0 ^ 2), HasDerivAt Real.sqrt (1 / (2*Real.sqrt t)) t := by
    filter_upwards [lt_mem_nhds he] with t ht using Real.hasDerivAt_sqrt ht.ne'
  have hd := (hasDerivAt_const (g 0^2) (1:ℝ)).fun_div
    ((Real.hasDerivAt_sqrt he.ne').const_mul 2) (by positivity)
  have hj := h.post (g := Real.sqrt) (r := fun t => 1 / (2*Real.sqrt t)) hn hd
  have eq : Real.sqrt ∘ (fun t => g t^2) = g := by
    funext t
    exact Real.sqrt_sq (hp t).le
  rw [eq] at hj
  have hs (t : ℝ) : HasDerivAt (fun z : ℝ => z^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).fun_pow 2
  have hj2 := hj.post (g := fun t => t^2) (r := fun t => 2*t)
    (Eventually.of_forall hs) (by simpa using (hasDerivAt_id' (g 0)).const_mul 2)
  exact ⟨_,_,hj,h.first.unique hj2.first,h.second.unique hj2.second⟩

end Fill

