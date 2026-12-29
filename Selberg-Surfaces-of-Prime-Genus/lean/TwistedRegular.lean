import SlashBase
import SlashLaplace
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

open InnerProductSpace

/-- The analytic conditions at a common (possibly enlarged) period.
The zero function is included so that sums and scalar multiples are closed. -/
structure RegularAt (L : ℕ) (μ : ℝ) (f : Form) : Prop where
  sm : smooth f
  eig : eigen f μ
  bd : ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C
  cusp : vanish L f

variable {f g : Form} {L : ℕ}

private theorem at_two (hf : smooth f) (z : ℍ) : ContDiffAt ℝ 2 f z :=
  (hf.contDiffAt (openH.mem_nhds (show (z:ℂ) ∈ H from z.im_pos))).of_le (by simp)

theorem RegularAt.zero : RegularAt L μ 0 := by
  refine ⟨?_,?_,⟨0,by simp⟩,?_⟩
  · exact contDiffOn_const
  · intro z
    change -((z.im:ℂ)^2) * (Δ (fun _ : ℂ => (0:ℂ))) z = (μ:ℂ)*0
    simp
  · intro γ y hy
    simp [slice]

theorem RegularAt.add (hf : RegularAt L μ f) (hg : RegularAt L μ g) :
    RegularAt L μ (f+g) := by
  refine ⟨hf.sm.add hg.sm, ?_, ?_, ?_⟩
  · intro z
    rw [(at_two hf.sm z).laplacian_add (at_two hg.sm z), mul_add, hf.eig z,
      hg.eig z, Pi.add_apply, mul_add]
  · obtain ⟨a,ha⟩ := hf.bd
    obtain ⟨b,hb⟩ := hg.bd
    exact ⟨a+b,fun z => (norm_add_le _ _).trans (add_le_add (ha z) (hb z))⟩
  · intro γ y hy
    change (∫ x in (0:ℝ)..(L:ℝ), slice f γ hy x + slice g γ hy x) = 0
    rw [intervalIntegral.integral_add
       ((slice_cont hf.sm γ hy).intervalIntegrable _ _)
       ((slice_cont hg.sm γ hy).intervalIntegrable _ _),
       hf.cusp γ y hy, hg.cusp γ y hy, add_zero]

theorem RegularAt.smul (hf : RegularAt L μ f) (c : ℂ) :
    RegularAt L μ (c • f) := by
  refine ⟨hf.sm.const_smul c, ?_, ?_, ?_⟩
  · intro z
    rw [laplacian_smul c (at_two hf.sm z), Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_left_comm _ c, hf.eig z, mul_left_comm]
  · obtain ⟨a,ha⟩ := hf.bd
    refine ⟨‖c‖*a,fun z => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (ha z) (norm_nonneg _)
  · intro γ y hy
    change (∫ x in (0:ℝ)..(L:ℝ), c • slice f γ hy x) = 0
    rw [intervalIntegral.integral_smul, hf.cusp γ y hy, smul_zero]

theorem RegularAt.sum (n : ℕ) (f : ℕ → Form)
    (hf : ∀ i ∈ Finset.range n, RegularAt L μ (f i)) :
    RegularAt L μ (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using (RegularAt.zero (L:=L) (μ:=μ))
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hi)))).add (hf n (by simp))

def lower (l : Good M) (b : ℕ) (f : Form) : Form :=
  f ∘ (fun z : ℂ => (z+b)/l.val)

theorem lower_smooth (l : Good M) (b : ℕ) (hf : smooth f) :
    smooth (lower l b f) := by
  exact ContDiffOn.comp (f := fun z : ℂ => (z+b)/l.val) hf (by fun_prop)
    (fun z hz => (branch l b ⟨z,hz⟩).im_pos)

theorem lower_eigen (l : Good M) (b : ℕ) (hf : smooth f) (he : eigen f μ) :
    eigen (lower l b f) μ := by
  intro z
  let u := fun x : ℂ => (x+b)/l.val
  have ha : AnalyticAt ℂ u z := by
    unfold u
    simp only [div_eq_mul_inv]
    fun_prop
  have hu : HasDerivAt u ((1:ℂ)/l.val) z :=
    ((hasDerivAt_id' (z:ℂ)).add_const (b:ℂ)).div_const _
  have hw : (branch l b z).im = z.im / l.val := by
    change (((z:ℂ)+b)/l.val).im = _
    rw [← Complex.ofReal_natCast l.val,Complex.div_ofReal_im,
      Complex.add_im,Complex.natCast_im,add_zero]
    rfl
  have h := he (branch l b z)
  rw [hw,Complex.ofReal_div,Complex.ofReal_natCast] at h
  change -((z.im:ℂ)^2) * (Δ (f ∘ u)) z = (μ:ℂ) * f (branch l b z)
  rw [hol_laplace (at_two hf (branch l b z)) ha hu, ← h,
    Complex.normSq_div,Complex.normSq_natCast,map_one]
  change _ = -(((z.im:ℂ) / l.val)^2) * (Δ f) (u z)
  push_cast
  simp only [div_eq_mul_inv,mul_inv]
  ring

namespace Base
variable (B : Base M μ)
theorem regularAt (v : B.V) : RegularAt M μ (B.form v) := by
  by_cases h : v = 0
  · rw [h,map_zero]
    exact RegularAt.zero
  obtain ⟨⟨hs,_,he,hb,hc⟩,_⟩ := B.cusp v h
  exact ⟨hs,he,hb,hc⟩

end Base
end Fill.Lift.Slash
