import DomainCuspDeriv

/-! Positive mass of nonzero filled test functions on the level surface. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set UpperHalfPlane MeasureTheory CongruenceSubgroup Q Filter
open scoped Pointwise

variable {N : ℕ} {u : ℍ → ℝ}

/-- The support is open and Γ(N)-invariant. If its intersection with a
fundamental domain is null, its entire lift has zero hyperbolic area. -/
theorem test_support_pos (hn : 2 < N) (hu : u ∈ tests N) (hne : u ≠ 0) :
    0 < area N (Function.support u) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨⟨f,hf,he⟩,hi⟩ := hu
  have hc : Continuous u :=
    (hf.continuousOn.comp_continuous continuous_coe (fun z => z.im_pos)).congr he
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
  have ho : IsOpen (Function.support u) := isOpen_ne_fun hc continuous_const
  have hp := Witness.open_mass ho ⟨z,hz⟩
  have hinv (g : Gamma N) : g • Function.support u = Function.support u := by
    ext w
    rw [mem_smul_set_iff_inv_smul_mem,Function.mem_support,Function.mem_support]
    change u (g.val⁻¹ • w) ≠ 0 ↔ _
    rw [hi _ ((Gamma N).inv_mem g.property)]
  rw [area,Measure.restrict_apply' (measurableSet_region N)]
  exact pos_iff_ne_zero.mpr fun h =>
    hp.ne' ((region_fundamental hn).measure_zero_of_invariant _ hinv h)

theorem filled_moments [NeZero N] (d : Area (area N)) (hu : u ∈ filledTests N) :
    Integrable (fun z => d.w z * u z) (area N) ∧
    Integrable (fun z => d.w z * u z^2) (area N) := by
  obtain ⟨hc,B,hb⟩ := regularity (Nat.pos_of_ne_zero (NeZero.ne N)) hu
  refine ⟨d.finite.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hb), ?_⟩
  apply d.finite.mul_bdd (c := B^2) (g := fun z => u z^2) (hc.aestronglyMeasurable.pow 2)
  exact Eventually.of_forall fun z => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z) _

theorem mass2_pos_of_filled (hn : 2 < N) (d : Area (area N))
    (hu : u ∈ filledTests N) (hne : u ≠ 0) : 0 < mass2 d u := by
  let : NeZero N := ⟨by omega⟩
  have hs : Function.support (fun z => d.w z * u z^2) = Function.support u := by
    ext z
    simp [Function.mem_support,(d.pos z).ne']
  rw [mass2,integral_pos_iff_support_of_nonneg
    (fun z => mul_nonneg (d.pos z).le (sq_nonneg _)) (filled_moments d hu).2,hs]
  exact test_support_pos hn hu.1 hne

theorem filled_mass2_pos [NeZero N] {F : X → ℝ} (hn : 7 ≤ N) (h : Uniformized N F)
    (hu : u ∈ filledTests N) (hne : u ≠ 0) :
    0 < mass2 (filledArea (area N) hn h) u :=
  mass2_pos_of_filled (by omega) _ hu hne

/-- In the smooth filled class only the mean and nonvanishing need to
be checked. Finite energy and finite moments follow from the extension. -/
theorem filled_test_iff [NeZero N] (hn : 2 < N) (d : Area (area N)) :
    Test d coords (filledTests N) u ↔ u ∈ filledTests N ∧ u ≠ 0 ∧
      (∫ z, d.w z * u z ∂area N) = 0 := by
  constructor
  · intro ht
    refine ⟨ht.mem, ?_, ht.zero⟩
    intro he
    have hp := ht.norm
    simp [he,mass2] at hp
  · rintro ⟨hu,hne,hz⟩
    obtain ⟨hx,hy,_⟩ := Edge.frame_data hu.1
    obtain ⟨hi,hs⟩ := filled_moments d hu
    exact ⟨hu,hx,hy,filled_grad_integrable hu,hi,hs,hz,mass2_pos_of_filled hn d hu hne⟩

variable {v : ℍ → ℝ}

theorem filled_sum_mem (hu : u ∈ filledTests N) (hv : v ∈ filledTests N) :
    (fun z => u z + v z) ∈ filledTests N := by
  obtain ⟨⟨⟨f,hf,he⟩,hi⟩,hu'⟩ := hu
  obtain ⟨⟨⟨g,hg,hg'⟩,hj⟩,hv'⟩ := hv
  refine ⟨⟨⟨fun z => f z + g z,hf.add hg,fun z => congrArg₂ (· + ·) (he z) (hg' z)⟩,
    fun a ha z => congrArg₂ (· + ·) (hi a ha z) (hj a ha z)⟩,fun a => ?_⟩
  obtain ⟨p,hp,ep⟩ := hu' a
  obtain ⟨q,hq,eq⟩ := hv' a
  exact ⟨fun z => p z + q z,hp.add hq,fun z => congrArg₂ (· + ·) (ep z) (eq z)⟩

theorem filled_product_integrable [NeZero N] (d : Area (area N))
    (hu : u ∈ filledTests N) (hv : v ∈ filledTests N) :
    Integrable (fun z => d.w z * u z * v z) (area N) := by
  obtain ⟨hc,C,hC⟩ := regularity (Nat.pos_of_ne_zero (NeZero.ne N)) hv
  exact (filled_moments d hu).1.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hC)

/-- Polarization gives absolute integrability of the bilinear Dirichlet
form, including mixed pairs in the weak eigenfunction identity. -/
theorem filled_pairing_integrable [NeZero N]
    (hu : u ∈ filledTests N) (hv : v ∈ filledTests N) :
    Integrable (fun z =>
      deriv (u ∘ (coords z).x) 0 * deriv (v ∘ (coords z).x) 0 +
      deriv (u ∘ (coords z).y) 0 * deriv (v ∘ (coords z).y) 0) (area N) := by
  obtain ⟨ux,uy,_⟩ := Edge.frame_data hu.1
  obtain ⟨vx,vy,_⟩ := Edge.frame_data hv.1
  have hi := (((filled_grad_integrable (filled_sum_mem hu hv)).sub
    (filled_grad_integrable hu)).sub (filled_grad_integrable hv)).div_const (2:ℝ)
  refine hi.congr (Eventually.of_forall fun z => ?_)
  have hx : deriv ((fun w => u w + v w) ∘ (coords z).x) 0 =
      deriv (u ∘ (coords z).x) 0 + deriv (v ∘ (coords z).x) 0 := deriv_add (ux z) (vx z)
  have hy : deriv ((fun w => u w + v w) ∘ (coords z).y) 0 =
      deriv (u ∘ (coords z).y) 0 + deriv (v ∘ (coords z).y) 0 := deriv_add (uy z) (vy z)
  simp only [grad,Pi.sub_apply,hx,hy]
  ring

end Fill.Surface
