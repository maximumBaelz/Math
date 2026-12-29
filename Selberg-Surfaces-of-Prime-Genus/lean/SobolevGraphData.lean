import Infimum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! The weighted function and both normalized derivatives as actual L² vectors. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped RealInnerProductSpace
namespace Fill.Q.Sobolev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Product topology, equivalently convergence in each of the three L² norms. -/
abbrev Triple (μ : Measure Ω) := Lp ℝ 2 μ × Lp ℝ 2 μ × Lp ℝ 2 μ

def mass (p : Triple μ) : ℝ := ‖p.1‖ ^ 2
def dirichlet (p : Triple μ) : ℝ := ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2

def weighted (d : Area μ) (u : Ω → ℝ) (x : Ω) := Real.sqrt (d.w x) * u x
def dx (a : Frame Ω) (u : Ω → ℝ) (x : Ω) := deriv (u ∘ (a x).x) 0
def dy (a : Frame Ω) (u : Ω → ℝ) (x : Ω) := deriv (u ∘ (a x).y) 0

theorem root_mem (d : Area μ) : MemLp (fun x => Real.sqrt (d.w x)) 2 μ := by
  rw [memLp_two_iff_integrable_sq d.finite.aemeasurable.sqrt.aestronglyMeasurable]
  exact d.finite.congr (Eventually.of_forall fun x => (Real.sq_sqrt (d.pos x).le).symm)

/-- This vector represents the constant one for the weighted area. -/
def root (d : Area μ) : Lp ℝ 2 μ := (root_mem d).toLp _

theorem weighted_sq (d : Area μ) (u : Ω → ℝ) (x : Ω) :
    weighted d u x ^ 2 = d.w x * u x ^ 2 := by
  rw [weighted, mul_pow, Real.sq_sqrt (d.pos x).le]

theorem l2_sq {v : Lp ℝ 2 μ} {f : Ω → ℝ} (hv : ⇑v =ᵐ[μ] f) :
    ‖v‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [Real.inner_apply, hx, sq]

/-- A smooth graph point records all three functions up to almost-everywhere
equality. No strict mass constraint is imposed here. -/
structure Represents (d : Area μ) (a : Frame Ω) (u : Ω → ℝ) (p : Triple μ) : Prop where
  regX : ∀ x, DifferentiableAt ℝ (u ∘ (a x).x) 0
  regY : ∀ x, DifferentiableAt ℝ (u ∘ (a x).y) 0
  value : ⇑p.1 =ᵐ[μ] weighted d u
  horiz : ⇑p.2.1 =ᵐ[μ] dx a u
  vert : ⇑p.2.2 =ᵐ[μ] dy a u

variable {d : Area μ} {a : Frame Ω} {P : Set (Ω → ℝ)} {u : Ω → ℝ} {p : Triple μ}

theorem Represents.mass_eq (h : Represents d a u p) : mass p = mass2 d u := by
  rw [mass, l2_sq h.value, mass2]
  simp_rw [weighted_sq]

theorem Represents.weighted_integrable (h : Represents d a u p) :
    Integrable (fun x => d.w x * u x ^ 2) μ := by
  have hi := ((memLp_congr_ae h.value).mp (Lp.memLp _)).integrable_sq
  simpa only [weighted_sq] using hi

theorem Represents.partial_integrable (h : Represents d a u p) :
    Integrable (fun x => dx a u x ^ 2) μ ∧ Integrable (fun x => dy a u x ^ 2) μ :=
  ⟨((memLp_congr_ae h.horiz).mp (Lp.memLp _)).integrable_sq,
   ((memLp_congr_ae h.vert).mp (Lp.memLp _)).integrable_sq⟩

theorem Represents.energy_eq (h : Represents d a u p) :
    dirichlet p = energy a d u := by
  rw [dirichlet, l2_sq h.horiz, l2_sq h.vert, conformal,
    ← integral_add h.partial_integrable.1 h.partial_integrable.2]
  rfl

theorem Represents.mean_pair (h : Represents d a u p) :
    Integrable (fun x => d.w x * u x) μ ∧
      ⟪root d, p.1⟫ = ∫ x, d.w x * u x ∂μ := by
  have he : (fun x => ⟪root d x, p.1 x⟫) =ᵐ[μ] fun x => d.w x * u x := by
    have hr : ⇑(root d) =ᵐ[μ] (fun x => Real.sqrt (d.w x)) := (root_mem d).coeFn_toLp
    filter_upwards [hr, h.value] with x hx hu
    rw [Real.inner_apply, hx, hu, weighted, ← mul_assoc, Real.mul_self_sqrt (d.pos x).le]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) (root d) p.1).congr he,
    (L2.inner_def _ _).trans (integral_congr_ae he)⟩

theorem Represents.test (h : Represents d a u p) (hu : u ∈ P)
    (hm : ⟪root d, p.1⟫ = 0) (hp : p.1 ≠ 0) : Test d a P u := by
  refine ⟨hu, h.regX, h.regY, h.partial_integrable.1.add h.partial_integrable.2,
    h.mean_pair.1, h.weighted_integrable, h.mean_pair.2.symm.trans hm, ?_⟩
  rw [← h.mass_eq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp)

/-- The measurability needed when passing from the original smooth tests to
L². On the modular surfaces all three functions are continuous. -/
def MeasurableClass (μ : Measure Ω) (a : Frame Ω) (P : Set (Ω → ℝ)) : Prop :=
  ∀ u ∈ P, AEStronglyMeasurable u μ ∧
    AEStronglyMeasurable (dx a u) μ ∧ AEStronglyMeasurable (dy a u) μ

theorem represent_test (hc : MeasurableClass μ a P) (h : Test d a P u) :
    ∃ p : Triple μ, Represents d a u p := by
  obtain ⟨hu,hx,hy⟩ := hc u h.mem
  have hw : MemLp (weighted d u) 2 μ := by
    apply (memLp_two_iff_integrable_sq (f := weighted d u)
      (d.finite.aemeasurable.sqrt.aestronglyMeasurable.mul hu)).mpr
    simp_rw [weighted_sq]
    exact h.square
  have h₁ : MemLp (dx a u) 2 μ := by
    apply (memLp_two_iff_integrable_sq hx).mpr
    apply h.dir.mono' (hx.pow 2)
    exact Eventually.of_forall fun x => by
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : MemLp (dy a u) 2 μ := by
    apply (memLp_two_iff_integrable_sq hy).mpr
    apply h.dir.mono' (hy.pow 2)
    exact Eventually.of_forall fun x => by
      rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  exact ⟨(hw.toLp _, h₁.toLp _, h₂.toLp _),
    h.regX, h.regY, hw.coeFn_toLp, h₁.coeFn_toLp, h₂.coeFn_toLp⟩

end Fill.Q.Sobolev
