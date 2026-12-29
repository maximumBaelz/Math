import Profile
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

/-- One-dimensional 2-jet of a chart restriction. -/
structure Jet (f : ℝ → ℝ) (v A : ℝ) : Prop where
  near : ∀ᶠ x in 𝓝 (0:ℝ), DifferentiableAt ℝ f x
  first : HasDerivAt f v 0
  second : HasDerivAt (deriv f) A 0

variable {f g : ℝ → ℝ} {u v A B : ℝ}

theorem Jet.sub (hf : Jet f u A) (hg : Jet g v B) :
    Jet (fun x => f x - g x) (u-v) (A-B) := by
  refine ⟨?_, hf.first.fun_sub hg.first, ?_⟩
  · filter_upwards [hf.near, hg.near] with x h k using h.sub k
  · apply (hf.second.fun_sub hg.second).congr_of_eventuallyEq
    filter_upwards [hf.near, hg.near] with x h k
    exact (h.hasDerivAt.fun_sub k.hasDerivAt).deriv

theorem Jet.post (hf : Jet f u A) {r : ℝ → ℝ}
    (hg : ∀ᶠ x in 𝓝 (f 0), HasDerivAt g (r x) x)
    (hr : HasDerivAt r B (f 0)) :
    Jet (g ∘ f) (r (f 0)*u) (B*u^2 + r (f 0)*A) := by
  have hn := hf.first.continuousAt.eventually hg
  refine ⟨?_, hg.self_of_nhds.comp 0 hf.first, ?_⟩
  · filter_upwards [hf.near, hn] with x h k using k.differentiableAt.comp x h
  · have hv := (hr.comp 0 hf.first).fun_mul hf.second
    rw [hf.first.deriv, Function.comp_apply,
      show B*u*u + r (f 0)*A = B*u^2 + r (f 0)*A by ring] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards [hf.near, hn] with x h k
    exact (k.comp x h.hasDerivAt).deriv

theorem Jet.max_nonpos (hf : Jet f u A) (hm : IsLocalMax f 0) : A ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos
    (show deriv (deriv f) 0 > 0 by rwa [hf.second.deriv]) hm.deriv_eq_zero
    hf.first.continuousAt
  have same : f =ᶠ[𝓝 (0:ℝ)] (fun _ => f 0) := by
    filter_upwards [hm, hmin] with x hx hy using le_antisymm hx hy
  have eq := same.deriv.deriv.eq_of_nhds
  simp [hf.second.deriv] at eq
  exact hp.ne' eq

theorem Jet.compare (hf : Jet f u A) (hg : Jet g v B)
    (hm : IsLocalMax (fun x => f x - g x) 0) : A ≤ B :=
  sub_nonpos.mp ((hf.sub hg).max_nonpos hm)

variable {X : Type*}

/-- A pair of coordinate curves through a point, scaled by its hyperbolic height. -/
structure Axes (p : X) where
  x : ℝ → X
  y : ℝ → X
  x0 : x 0 = p
  y0 : y 0 = p

structure Data where
  x : ℝ
  y : ℝ
  xx : ℝ
  yy : ℝ

def Data.lap (j : Data) := j.xx + j.yy
def Data.grad (j : Data) := j.x^2 + j.y^2
def Data.post (j : Data) (v A : ℝ) : Data :=
  ⟨v*j.x, v*j.y, A*j.x^2 + v*j.xx, A*j.y^2 + v*j.yy⟩

theorem Data.post_lap (j : Data) (v A : ℝ) :
    (j.post v A).lap = A*j.grad + v*j.lap := by
  unfold Data.post Data.lap Data.grad
  ring

structure ChartJet {p : X} (c : Axes p) (F : X → ℝ) (j : Data) : Prop where
  x : Jet (F ∘ c.x) j.x j.xx
  y : Jet (F ∘ c.y) j.y j.yy

variable {p : X} {c : Axes p} {F G : X → ℝ} {i j : Data}

theorem ChartJet.post (hf : ChartJet c F i) {r : ℝ → ℝ}
    (hg : ∀ᶠ x in 𝓝 (F p), HasDerivAt g (r x) x)
    (hr : HasDerivAt r B (F p)) :
    ChartJet c (g ∘ F) (i.post (r (F p)) B) := by
  constructor
  · have e : (F ∘ c.x) 0 = F p := by simp [c.x0]
    have h1 := hf.x.post (g := g) (r := r) (B := B) (by rwa [e]) (by rwa [e])
    rw [e] at h1
    exact h1
  · have e : (F ∘ c.y) 0 = F p := by simp [c.y0]
    have h1 := hf.y.post (g := g) (r := r) (B := B) (by rwa [e]) (by rwa [e])
    rw [e] at h1
    exact h1

theorem ChartJet.compare (hf : ChartJet c F i) (hg : ChartJet c G j)
    (hm : ∀ z, F z - G z ≤ F p - G p) : i.lap ≤ j.lap := by
  apply add_le_add
  · apply hf.x.compare hg.x
    exact Filter.Eventually.of_forall fun t => by simpa [c.x0] using hm (c.x t)
  · apply hf.y.compare hg.y
    exact Filter.Eventually.of_forall fun t => by simpa [c.y0] using hm (c.y t)

/-- A positive excess has a global maximum when all positive superlevels
are contained in compact sets. This formulation works on an orbifold as well. -/
theorem global_compare [TopologicalSpace X] (G H : X → ℝ) (cg : Continuous G) (ch : Continuous H)
    (cusp : ∀ δ : ℝ, 0 < δ → ∃ K : Set X, IsCompact K ∧ ∀ p, δ ≤ G p - H p → p ∈ K)
    (test : ∀ p : X, (∀ z, G z - H z ≤ G p - H p) → G p ≤ H p) :
    ∀ p, G p ≤ H p := by
  intro p
  by_contra! h
  obtain ⟨K, hk, hK⟩ := cusp (G p-H p) (sub_pos.mpr h)
  have hp := hK p le_rfl
  obtain ⟨q,hq,m⟩ := hk.exists_isMaxOn ⟨p,hp⟩ (cg.sub ch).continuousOn
  have hq' : G p-H p ≤ G q-H q := m hp
  have hm : ∀ z, G z - H z ≤ G q - H q := by
    intro z
    rcases le_total (G z-H z) (G p-H p) with hl | hr
    · exact hl.trans hq'
    · exact m (hK z hr)
  linarith [test q hm]

end Fill

