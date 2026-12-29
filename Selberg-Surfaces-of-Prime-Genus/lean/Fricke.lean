import FrickeAction
import SlashPull
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Matrix Set Filter Topology
open scoped MatrixGroups Laplacian ContDiff
open Fill.Lift Fill.Lift.Slash
namespace Selberg.Fricke

variable {q r M : ℕ} {a b : ℤ} {f v : TestFn} {μ : ℝ}

/-- In a chart at any cusp, the dilated horizontal line is affine after
a change of unimodular coordinates. Its period need only divide `q*M`. -/
private theorem long_period (hq : 0 < q) (G : SL(2, ℤ)) (hf : Cusp M f μ)
    (he : ∀ z : ℍ, v z = f (G • dilate hq z : ℍ)) : vanish (q*M) v := by
  intro γ y hy
  obtain ⟨δ, s, t, j, hs, hj, e⟩ := affine hq γ
  have hM : s * ((q*M : ℕ) : ℝ) = j • (M : ℝ) := by
    rw [zsmul_eq_mul] at hj ⊢
    push_cast at hj ⊢
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne' : (q : ℝ) ≠ 0)
    linear_combination (M : ℝ) * hj
  have hY := mul_pos hs hy
  let u := slice f (G*δ) hY
  have hp : invariant M f := fun g hg => hf.2.1 g hg.2.2.1
  have hu : Function.Periodic u (M : ℝ) := periodic hp (G*δ) hY
  have hc : Continuous u := slice_cont hf.1.1 (G*δ) hY
  have h0 : (∫ x in (0:ℝ)..(M:ℝ), u x) = 0 := hf.2.2.2 (G*δ) _ hY
  have eq : slice v γ hy = fun x => u (s*x+t) := by
    funext x
    have ev : dilate hq (γ • Fill.point x y hy) = δ • Fill.point (s*x+t) (s*y) hY :=
      UpperHalfPlane.ext (e x y hy hY)
    unfold u slice
    rw [he, ev, mul_smul]
  rw [eq, intervalIntegral.integral_comp_mul_add u hs.ne', mul_zero, zero_add,
    hM, add_comm _ t, hu.intervalIntegral_add_zsmul_eq j t hc.intervalIntegrable,
    hu.intervalIntegral_add_eq t 0, zero_add, h0, smul_zero, smul_zero]

/-- Periodicity of the transformed form at level `M` removes the factor `q`. -/
private theorem shorten (hq : 0 < q) (hs : smooth v) (hi : invariant M v)
    (hv : vanish (q*M) v) : vanish M v := by
  intro γ y hy
  have e := (periodic hi γ hy).intervalIntegral_add_zsmul_eq (q : ℤ) 0
    (slice_cont hs γ hy).intervalIntegrable
  rw [zero_add, zero_add, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, hv γ y hy,
    zsmul_eq_mul, Int.cast_natCast] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr hq.ne')

/-- Smoothness and the weight-zero Laplace equation depend only on
values in the upper half-plane. -/
private theorem regular (hq : 0 < q) (G : SL(2, ℤ)) (hf : Eigen f μ)
    (he : ∀ z : ℍ, v z = f (G • dilate hq z : ℍ)) : smooth v ∧ eigen v μ := by
  let u := rescale q (f ∘ mob G)
  have hu : smooth u := smooth_scale (smooth_pull G hf.1) hq
  have hd : eigen u μ := eigen_scale (smooth_pull G hf.1) (eigen_pull G hf.1 hf.2.2) hq
  have eq : EqOn v u H := by
    intro z hz
    let w : ℍ := ⟨z, hz⟩
    change v w = f (mob G (dilate hq w))
    rw [he, mob_eq]
  refine ⟨hu.congr eq, fun z => ?_⟩
  have hmem : (z : ℂ) ∈ H := z.im_pos
  have el : v =ᶠ[𝓝 (z : ℂ)] u := eventually_of_mem (openH.mem_nhds hmem) fun _ hz => eq hz
  rw [(InnerProductSpace.laplacian_congr_nhds el).eq_of_nhds, el.eq_of_nhds]
  exact hd z

/-- The partial Fricke transformation preserves the entire cusp predicate,
including nonvanishing. Its extension outside the half-plane is arbitrary. -/
theorem cusp (h : (q : ℤ) * a - (r : ℤ) * b = 1) (hq : 0 < q)
    (hf : Cusp (q*r) f μ) (he : ∀ z : ℍ, v z = f (w q r a b h hq z)) :
    Cusp (q*r) v μ := by
  have hi (γ : SL(2, ℤ)) (hγ : ((q*r : ℕ) : ℤ) ∣ γ 1 0) (z : ℍ) :
      v (γ • z : ℍ) = v z := by
    obtain ⟨δ, hδ, ht⟩ := normalizes h hq γ hγ
    rw [he, ht, hf.2.1 δ hδ, he]
  obtain ⟨hs, hd⟩ := regular hq (g q r a b h) hf.1 he
  refine ⟨⟨hs, ?_, hd⟩, hi, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hf.1.2.1
    obtain ⟨γ, hγ, hw⟩ := square h hq
    refine ⟨w q r a b h hq z, ?_⟩
    rw [he, hw, hf.2.1 γ hγ]
    exact hz
  · obtain ⟨C, hb⟩ := hf.2.2.1
    refine ⟨C, fun z => ?_⟩
    rw [he]
    exact hb _
  · exact shorten hq hs (fun γ hγ => hi γ hγ.2.2.1)
      (long_period hq (g q r a b h) hf he)

end Selberg.Fricke
