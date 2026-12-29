import Densities
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ComplexConjugate
namespace Fill.Disc

/-- A holomorphic immersion of the open unit disk into itself. -/
structure Immersion (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f (ball 0 1)
  maps : MapsTo f (ball 0 1) (ball 0 1)
  unramified : ∀ z ∈ ball (0:ℂ) 1, deriv f z ≠ 0

/-- The density of the pullback of the Poincaré metric by a complex map. -/
def pullback (f : ℂ → ℂ) (z : ℂ) : ℝ := 2 * ‖deriv f z‖ / (1 - ‖f z‖ ^ 2)

theorem den_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < 1 - ‖a‖ ^ 2 := by
  nlinarith [norm_nonneg a]

theorem move_maps {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (move a) (ball 0 1) (ball 0 1) := by
  intro z hz
  simpa [mem_ball] using (move_data ha (by simpa [mem_ball] using hz : ‖z‖ < 1)).2

theorem move_hol {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (move a) (ball 0 1) := by
  intro z hz
  have h := (move_data ha (by simpa [mem_ball] using hz : ‖z‖ < 1)).1
  exact (((hasDerivAt_id' z).const_add a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_add 1) h).differentiableAt.differentiableWithinAt

/-- The inverse disk automorphism has parameter `-a`. -/
theorem move_inverse {a : ℂ} (ha : ‖a‖ < 1) :
    LeftInvOn (move (-a)) (move a) (ball 0 1) := by
  intro z hz
  have h := move_data ha (by simpa [mem_ball] using hz : ‖z‖ < 1)
  have h' := (move_data (a := -a) (by rwa [norm_neg]) h.2).1
  have e : move a z * (1 + conj a * z) = a + z := div_mul_cancel₀ _ h.1
  rw [move, div_eq_iff h', map_neg]
  linear_combination e

/-- The differential of the automorphism taking `a` to zero, evaluated at `a`. -/
theorem move_center_deriv {a : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (move (-a)) (((1 - ‖a‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) a := by
  have hn := (move_data (a := -a) (by rwa [norm_neg]) ha).1
  have hd := ((hasDerivAt_id' a).const_add (-a)).div
    (((hasDerivAt_id' a).const_mul (conj (-a))).const_add 1) hn
  have e : 1 + conj (-a) * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_neg, neg_mul, mul_comm (conj a), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub, Complex.ofReal_one, sub_eq_add_neg]
  simp only [one_mul, neg_add_cancel, zero_mul, sub_zero, sq, div_self_mul_self'] at hd
  rw [e, ← Complex.ofReal_inv] at hd
  exact hd

variable {f : ℂ → ℂ}

theorem Immersion.image (h : Immersion f) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖f z‖ < 1 := by simpa [mem_ball] using h.maps hz

theorem Immersion.positive (h : Immersion f) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    0 < pullback f z :=
  div_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (h.unramified z hz))) (den_pos (h.image hz))

theorem Immersion.continuous (h : Immersion f) : ContinuousOn (pullback f) (ball 0 1) :=
  (continuousOn_const.mul (h.hol.deriv isOpen_ball).continuousOn.norm).div
    (continuousOn_const.sub (h.hol.continuousOn.norm.pow 2))
    (fun _ hz => (den_pos (h.image hz)).ne')

/-- Postcomposition by the disk automorphism centered at the image gives exactly
the normalized derivative occurring in the Schwarz estimate. -/
theorem normalized_map (hol : DifferentiableOn ℂ f (ball 0 1))
    (maps : MapsTo f (ball 0 1) (ball 0 1)) (z : ℂ) (hz : ‖z‖ < 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧
      g z = 0 ∧ pullback f z = 2 * ‖deriv g z‖ := by
  have hb : z ∈ ball (0:ℂ) 1 := by simpa [mem_ball]
  have ha : ‖f z‖ < 1 := by simpa [mem_ball] using maps hb
  have ha' : ‖-f z‖ < 1 := by rwa [norm_neg]
  refine ⟨move (-f z) ∘ f, (move_hol ha').comp hol maps, (move_maps ha').comp maps,
    by simp [move], ?_⟩
  have hd := (move_center_deriv ha).comp z
    (hol.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
  rw [hd.deriv, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (den_pos ha).le),
    pullback, div_eq_mul_inv]
  ring

theorem Immersion.developing (h : Immersion f) : Developing (pullback f) :=
  ⟨h.continuous, fun z hz => h.positive (by simpa [mem_ball]), normalized_map h.hol h.maps⟩

theorem contracts (hol : DifferentiableOn ℂ f (ball 0 1))
    (maps : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    pullback f z ≤ 2 / (1 - ‖z‖ ^ 2) := by
  obtain ⟨g, hd, hm, h0, e⟩ := normalized_map hol maps z hz
  exact e.trans_le (pick hz hd hm h0)

end Fill.Disc
