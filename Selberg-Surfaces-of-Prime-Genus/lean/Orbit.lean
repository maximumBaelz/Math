import Smooth
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

/-- Value formulas in normalized coordinates. For a primitive bottom row
(c,d), take u=cx+d and v=cy. Neither derivatives nor a PDE are supplied. -/
def ax (u v : ℝ) := 2*u*v/(u^2+v^2)
def byCoord (u v : ℝ) := v^2/(u^2+v^2)

theorem coord {u v : ℝ} (hn : 0 < u^2+v^2) :
    byCoord u v ∈ Icc 0 1 ∧ ax u v ∈ Icc (-2) 2 ∧
    ax u v^2 = 4*byCoord u v*(1-byCoord u v) := by
  unfold ax byCoord
  refine ⟨⟨by positivity,(div_le_iff₀ hn).mpr (by nlinarith)⟩,
    ⟨(le_div_iff₀ hn).mpr ?_,(div_le_iff₀ hn).mpr ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (u+v)]
  · nlinarith [sq_nonneg (u-v)]
  · field_simp
    ring

variable {X : Type*} {p : X}

structure Orbit (c : Axes p) (T : X → ℝ) (Y : ℝ) where
  I : Type
  id : I
  m : I → ℝ
  u : I → ℝ
  v : I → ℝ
  pos : ∀ i, 0 < u i ^ 2 + v i ^ 2
  idv : v id = 0
  nonneg : ∀ i, 0 ≤ m i
  identity : m id = Y^2
  sum : Summable m
  horiz : (fun t => T (c.x t)^2) =ᶠ[𝓝 0] fun t =>
    ∑' i, m i * Kernel.f 0 (ax (u i) (v i)) (byCoord (u i) (v i)) t
  vert : (fun t => T (c.y t)^2) =ᶠ[𝓝 0] fun t =>
    ∑' i, m i * Kernel.f 1 (2*byCoord (u i) (v i)) (byCoord (u i) (v i)) t

variable {c : Axes p} {T : X → ℝ} {Y : ℝ}

theorem Orbit.expand (o : Orbit c T Y) (ht : ∀ z, 0 < T z) :
    ∃ j, ChartJet c T j ∧ Nonempty (Expansion (T p) Y j) := by
  let a (i : o.I) := ax (o.u i) (o.v i)
  let b (i : o.I) := byCoord (o.u i) (o.v i)
  have ha (i : o.I) : a i ∈ Icc (-2) 2 := (coord (o.pos i)).2.1
  have hb (i : o.I) : b i ∈ Icc 0 1 := (coord (o.pos i)).1
  have hab (i : o.I) : a i ^ 2 = 4*b i*(1-b i) := (coord (o.pos i)).2.2
  have hc (i : o.I) : 2*b i ∈ Icc (-2) 2 := by
    constructor <;> linarith [(hb i).1, (hb i).2]
  obtain ⟨vx,wx,jx,fx,gx⟩ := Kernel.smooth_sum 0 o.sum o.nonneg ha hb o.horiz
  obtain ⟨vy,wy,jy,fy,gy⟩ := Kernel.smooth_sum 1 o.sum o.nonneg hc hb o.vert
  obtain ⟨r,B,hh,ex,exx⟩ := sqrt_jet (g := T ∘ c.x) (fun _ => ht _) jx
  obtain ⟨s,D,hv,ey,eyy⟩ := sqrt_jet (g := T ∘ c.y) (fun _ => ht _) jy
  simp only [Function.comp_apply, c.x0, c.y0] at ex exx ey eyy
  let j : Data := ⟨r,s,B,D⟩
  refine ⟨j, ⟨hh,hv⟩, ⟨⟨o.I, o.id, o.m, fun i => -o.m i*a i, fun i => o.m i*(1-2*b i),
    o.nonneg, ?_, o.identity, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i
    linear_combination (o.m i)^2 * hab i
  · simp [b, byCoord, o.idv, o.identity]
  · have he : T p^2 = ∑' i, o.m i := by
      simpa [Kernel.f, Kernel.u, Kernel.q, c.x0] using o.horiz.eq_of_nhds
    rw [he]
    exact o.sum.hasSum
  · have he : T p*j.x = vx/2 := by unfold j; dsimp; rw [ex]; ring
    rw [he]
    apply (fx.div_const 2).congr_fun
    intro i
    simp [Kernel.d1, Kernel.w, Kernel.q, Kernel.u]
    ring
  · have he : T p*j.y = vy/2 := by unfold j; dsimp; rw [ey]; ring
    rw [he]
    apply (fy.div_const 2).congr_fun
    intro i
    simp [Kernel.d1, Kernel.w, Kernel.q, Kernel.u]
    ring
  · have he : 2*(j.grad+j.lap*T p) = wx+wy := by
      unfold Data.grad Data.lap j
      dsimp
      rw [exx,eyy]
      ring
    rw [he]
    apply (gx.add gy).congr_fun
    intro i
    simp [Kernel.d2, Kernel.w, Kernel.q, Kernel.u]
    linear_combination -6*o.m i * hab i

end Fill

