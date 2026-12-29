import UniformCoverMaps
import AtCusps

/-! Construct the full disk chart from the projection of the half-plane
and the germ of the exponential coordinate at a single cusp. -/
set_option autoImplicit false
noncomputable section
open Set Filter Metric Topology UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped Manifold Classical
namespace Fill.Surface.UniformCover

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The local coordinate criterion at one point of the source plane. -/
def RegularAt (k : ℂ → S) (x : ℂ) : Prop :=
  ContinuousAt k x ∧ deriv ((extChartAt 𝓘(ℂ) (k x)) ∘ k) x ≠ 0

theorem RegularAt.congr {k l : ℂ → S} {x : ℂ}
    (hk : RegularAt k x) (he : k =ᶠ[𝓝 x] l) : RegularAt l x := by
  refine ⟨hk.1.congr he, ?_⟩
  have h : (extChartAt 𝓘(ℂ) (k x)) ∘ k =ᶠ[𝓝 x] (extChartAt 𝓘(ℂ) (l x)) ∘ l := by
    rw [he.eq_of_nhds]
    exact he.fun_comp _
  rw [← h.deriv_eq]
  exact hk.2

theorem RegularAt.comp {k : ℂ → S} {v : ℂ → ℂ} {x : ℂ}
    (hk : RegularAt k (v x)) (hv : deriv v x ≠ 0) : RegularAt (k ∘ v) x := by
  have hd := differentiableAt_of_deriv_ne_zero hv
  have he := (differentiableAt_of_deriv_ne_zero hk.2).hasDerivAt.comp x hd.hasDerivAt
  refine ⟨hk.1.comp hd.continuousAt, ?_⟩
  exact he.deriv.trans_ne (mul_ne_zero hk.2 hv)

theorem unramified_of_regular {j : D → S}
    (h : ∀ x : D, RegularAt (j ∘ cut) x) : Unramified j := by
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    have he := (h x).1.comp (show ContinuousAt (Subtype.val : D → ℂ) x from
      continuousAt_subtype_val)
    simpa only [Function.comp_def,cut_val] using he
  · intro x
    have he := (h x).2
    rw [Function.comp_apply, cut_val] at he
    exact he

variable {N : ℕ} [NeZero N]

/-- Equal cusp parameters differ by an integral multiple of the width.
This is a translation in the actual principal congruence subgroup. -/
theorem q_fibres {z v : ℍ} (h : qmap N z = qmap N v) :
    ∃ γ ∈ Gamma N, z = γ • v := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hA : (A N:ℂ) * (N:ℂ) = 2 * (Real.pi:ℂ) := by
    have ha : A N * N = 2*Real.pi := by
      have hN : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      unfold A
      field_simp
    exact_mod_cast ha
  have hc : Complex.I * (A N:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (A_pos (NeZero.pos N)).ne')
  refine ⟨T ^ (n*N : ℤ), ?_, ?_⟩
  · simpa using ModularGroup_T_pow_mem_Gamma (N:ℤ) (n*N) (dvd_mul_left _ _)
  apply UpperHalfPlane.ext
  rw [coe_T_zpow_smul_eq]
  push_cast
  apply mul_left_cancel₀ hc
  rw [hn]
  linear_combination -((n:ℂ)*Complex.I)*hA

/-- A local branch of the logarithm has nonzero derivative at its center. -/
theorem arg_regular {x : ℂ} (N : ℕ) [NeZero N] (hx : x ≠ 0) :
    deriv (Witness.arg N x) x ≠ 0 := by
  have hlog : x/x ∈ Complex.slitPlane := by rw [div_self hx]; simp
  have hd := (((Complex.hasDerivAt_log hlog).comp (h := fun w => w/x) x ((hasDerivAt_id' x).div_const x)).add_const
    (Complex.log x)).div_const (Complex.I * (A N:ℂ))
  have hc : Complex.I * (A N:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (A_pos (NeZero.pos N)).ne')
  exact hd.deriv.trans_ne (div_ne_zero
    (mul_ne_zero (inv_ne_zero (div_ne_zero hx hx)) (div_ne_zero one_ne_zero hx)) hc)

variable {ρ : ℍ → S} {c : ℂ → S}

/-- Factorization through the punctured disk, with the prescribed value
at the center. The choice of logarithm disappears by `q_fibres`. -/
def extend (N : ℕ) (ρ : ℍ → S) (o : S) (x : D) : S :=
  if (x : ℂ) = 0 then o else ρ (ofComplex (Witness.arg N 1 x))

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
theorem extend_q (hρ : ∀ γ ∈ Gamma N, ∀ z : ℍ, ρ (γ • z) = ρ z)
    (o : S) (z : ℍ) : extend N ρ o (q N z) = ρ z := by
  have hz : (q N z : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖(q N z : ℂ)‖ < 1 := by simpa only [mem_ball,dist_zero_right] using (q N z).property
  have hp := Witness.arg_pos (NeZero.pos N) one_ne_zero hz hq
  let v : ℍ := ⟨Witness.arg N 1 (q N z), hp⟩
  have he : qmap N v = qmap N z := Witness.arg_inv (NeZero.pos N) one_ne_zero hz
  obtain ⟨γ,hγ,hv⟩ := q_fibres he
  simp only [extend, hz, ↓reduceIte, ofComplex_apply_of_im_pos hp]
  exact (congrArg ρ hv).trans (hρ γ hγ z)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
theorem extend_near (hρ : ∀ γ ∈ Gamma N, ∀ z : ℍ, ρ (γ • z) = ρ z)
    (o : S) (a : ℂ) (ha : a ≠ 0) (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) (hx' : x ≠ 0) :
    extend N ρ o (cut x) = ρ (ofComplex (Witness.arg N a x)) := by
  have hp := Witness.arg_pos (NeZero.pos N) ha hx' (by simpa [mem_ball] using hx)
  let v : ℍ := ⟨Witness.arg N a x, hp⟩
  have he : q N v = cut x := by
    apply Subtype.ext
    simpa only [cut,hx,↓reduceDIte] using
      (show (q N v : ℂ) = x from Witness.arg_inv (NeZero.pos N) ha hx')
  rw [← he, extend_q hρ, ofComplex_apply_of_im_pos hp]

/-- A cusp chart only needs to agree on an arbitrarily small neighborhood
of zero. Away from zero we use the regular projection from the half-plane. -/
theorem extend_unramified
    (hρ : ∀ γ ∈ Gamma N, ∀ z : ℍ, ρ (γ • z) = ρ z)
    (hr : ∀ z : ℍ, RegularAt (ρ ∘ ofComplex) (z : ℂ))
    (hc : RegularAt c 0)
    (hm : ∀ᶠ w : ℂ in 𝓝 0, ∀ z : ℍ, qmap N z = w → c w = ρ z) :
    Unramified (extend N ρ (c 0)) := by
  apply unramified_of_regular
  intro x
  by_cases h : (x : ℂ) = 0
  · rw [h]
    apply hc.congr
    filter_upwards [hm, ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)] with w hw hw'
    by_cases h₀ : w = 0
    · subst w
      simp [extend,cut]
    rw [Function.comp_apply, extend_near hρ _ 1 one_ne_zero w hw' h₀]
    have hp := Witness.arg_pos (NeZero.pos N) one_ne_zero h₀ (by simpa [mem_ball] using hw')
    rw [ofComplex_apply_of_im_pos hp]
    exact hw _ (Witness.arg_inv (NeZero.pos N) one_ne_zero h₀)
  · have hp := Witness.arg_pos (NeZero.pos N) h h
      (by simpa only [mem_ball,dist_zero_right] using x.property)
    let v : ℍ := ⟨Witness.arg N x x, hp⟩
    apply ((hr v).comp (arg_regular N h)).congr
    filter_upwards [isOpen_ball.mem_nhds x.property, isOpen_ne.mem_nhds h] with w hw hw'
    exact (extend_near hρ _ x h w hw hw').symm

end Fill.Surface.UniformCover
