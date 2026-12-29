import InterfaceCore

set_option autoImplicit false
noncomputable section
namespace Interface

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff Topology

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : Fill.Form} {μ : ℝ}

/-- Restrict an arbitrary extension to the half-plane. -/
def restrict (f : Fill.Form) (z : ℍ) := f z

theorem restrict_apply {z : ℂ} (hz : 0 < z.im) (f : Fill.Form) :
    restrict f (ofComplex z) = f z := by
  rw [ofComplex_apply_of_im_pos hz]
  rfl

theorem restrict_ne (h : Fill.Cusp χ f μ) : restrict f ≠ 0 := by
  obtain ⟨z, hz⟩ := h.2.1
  intro e
  exact hz (congrFun e z)

theorem laplace_restrict (z : ℍ) :
    Δ (restrict f ∘ ofComplex) (z : ℂ) = Δ f (z : ℂ) := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply InnerProductSpace.laplacian_congr_nhds
  filter_upwards [Fill.Lift.openH.mem_nhds (show (z : ℂ) ∈ Fill.Lift.H from z.im_pos)]
    with w hw
  exact restrict_apply hw f

theorem principal_invariant (h : Fill.Cusp χ f μ) : Fill.Lift.invariant N f := by
  intro g hg z
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg.2.2.2
  rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at hd
  rw [h.2.2.2.1 g hg.2.2.1 z, hd, map_one, one_mul]

/-- A width-N period suffices for the arbitrary horizontal base point in gln. -/
theorem cusp_translate (h : Fill.Cusp χ f μ) (g : SL(2, ℤ)) (z : ℍ) :
    (∫ x in (0 : ℝ)..N, restrict f (g • (x +ᵥ z))) = 0 := by
  have per := Fill.Lift.periodic (principal_invariant h) g z.im_pos
  have h0 : (∫ x in (0 : ℝ)..N, Fill.Lift.slice f g z.im_pos x) = 0 :=
    h.2.2.2.2.2 g _ z.im_pos
  have eq : (fun x : ℝ => restrict f (g • (x +ᵥ z))) =
      fun x : ℝ => Fill.Lift.slice f g z.im_pos (x + z.re) := by
    funext x
    have shift : x +ᵥ z = Fill.point (x + z.re) z.im z.im_pos := by
      apply UpperHalfPlane.ext
      rw [coe_vadd]
      apply Complex.ext <;> simp [Fill.point]
    rw [shift]
    rfl
  rw [eq, intervalIntegral.integral_comp_add_right, zero_add, add_comm _ z.re,
      per.intervalIntegral_add_eq z.re 0, zero_add, h0]

theorem cusp_restrict (h : Fill.Cusp χ f μ) :
    FiniteCoverTheory.Statement.IsMaassForm χ (μ : ℂ) (restrict f) := by
  refine ⟨h.1.congr (fun w hw => restrict_apply hw f), ?_, ?_, ?_, cusp_translate h⟩
  · intro z
    rw [laplace_restrict]
    simpa only [restrict, Complex.ofReal_neg, Complex.ofReal_pow] using h.2.2.1 z
  · intro g hg z
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
    exact h.2.2.2.1 g hd z
  · intro g
    obtain ⟨C, hC⟩ := h.2.2.2.2.1
    refine ⟨0, Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun z => ?_)⟩
    simpa only [restrict, pow_zero, norm_one, mul_one] using hC (g • z)

/-- The lower-right entry of a matrix of Γ₀(N) maps to a unit modulo N. -/
theorem gamma_unit (g : SL(2, ℤ)) (hd : (N : ℤ) ∣ g 1 0) :
    IsUnit (g 1 1 : ZMod N) := by
  let a : Gamma0 N := ⟨g, Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)⟩
  exact (Group.isUnit a).map (Gamma0Map N)

theorem trivial_cusp (h : Selberg.Cusp N f μ) :
    Fill.Cusp (1 : DirichletCharacter ℂ N) f μ := by
  obtain ⟨⟨sm, ne, lap⟩, modl, bdd, cusp⟩ := h
  refine ⟨sm, ne, lap, ?_, bdd, cusp⟩
  intro g hg z
  rw [MulChar.one_apply (gamma_unit g hg), one_mul]
  exact modl g hg z

end Interface
