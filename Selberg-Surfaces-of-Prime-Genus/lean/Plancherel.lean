import Filling
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill
open MeasureTheory UpperHalfPlane Matrix Q
open scoped MatrixGroups ContDiff
namespace Surface

variable {N : ℕ} [NeZero N] {F : X → ℝ}

/-- Scalar form of the cuspidal and Eisenstein Parseval identities, on the
orthogonal complement of constants. The density combines all cusp channels
and the normalization of the scattering transform. No residual contribution. -/
structure Expansion (N : ℕ) (mass dir : ℝ) where
  mu : ℕ → ℝ
  coeff : ℕ → ℂ
  cusp : ∀ j, coeff j ≠ 0 → ∃ f, Lift.principalForm N f (mu j)
  density : ℝ → ℝ
  pos : ∀ᵐ t ∂volume, 0 ≤ density t
  sq : Summable (fun j => ‖coeff j‖ ^ 2)
  sq' : Summable (fun j => mu j * ‖coeff j‖ ^ 2)
  integrable : Integrable density
  moment : Integrable fun t => (1/4 + t^2) * density t
  parseval : mass = (∑' j, ‖coeff j‖ ^ 2) + ∫ t, density t
  dirichlet : dir = (∑' j, mu j * ‖coeff j‖ ^ 2) + ∫ t, (1/4 + t^2) * density t

def Plancherel (N : ℕ) [NeZero N] : Prop :=
  ∀ u, Test (cuspArea (area N)) coords (tests N) u →
    Nonempty (Expansion N (mass2 (cuspArea (area N)) u) (energy coords (cuspArea (area N)) u))

def CuspidalBound (N : ℕ) : Prop :=
  ∀ (μ : ℝ) (f : Form), Lift.principalForm N f μ → 1/4 ≤ μ

def HeckeFibres (N : ℕ) : Prop :=
  ∀ μ : ℝ, μ < 1/4 → (∃ f, Lift.principalForm N f μ) → Nonempty (Lift.Space (N^2) μ)

omit [NeZero N] in
theorem lower_series {m e : ℝ} (x : Expansion N m e) (h : CuspidalBound N) :
    1/4 * m ≤ e := by
  refine le_trans ?_ x.dirichlet.ge
  conv_lhs => rw [x.parseval]
  rw [mul_add,← tsum_mul_left,← integral_const_mul]
  refine add_le_add (Summable.tsum_le_tsum ?_ (x.sq.mul_left _) x.sq')
    (integral_mono_ae (x.integrable.const_mul _) x.moment ?_)
  · intro j
    by_cases hz : x.coeff j = 0
    · simp [hz]
    obtain ⟨f,hf⟩ := x.cusp j hz
    exact mul_le_mul_of_nonneg_right (h _ f hf) (sq_nonneg _)
  · filter_upwards [x.pos] with t ht
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) ht

theorem on_fibres (s : InputS) (ops : HeckeFibres N) : CuspidalBound N := by
  intro μ f hf
  by_contra! he
  obtain ⟨p⟩ := ops μ he ⟨f,hf⟩
  exact he.not_ge (Lift.spectral (NeZero.pos N) s (fun _ => ⟨f,hf⟩) p)

theorem lower_from_expansion (hn : 7 ≤ N) (h : Uniformized N F) (pl : Plancherel N)
    (hc : CuspidalBound N) : 1/4 ≤ cuspGap (area N) N := by
  apply le_csInf (both_nonempty hn h).1
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨x⟩ := pl u hu
  exact (le_div_iff₀ hu.norm).mpr (lower_series x hc)

end Surface
end Fill

