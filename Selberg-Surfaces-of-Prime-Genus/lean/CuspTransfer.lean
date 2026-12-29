import Triangles
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
namespace Lift

def tau (N : ℕ) : SL(2, ℤ) := ⟨!![1,(N:ℤ);0,1], by simp [det_fin_two]⟩

theorem normal_translate (g : SL(2, ℤ)) (N : ℕ) :
    principal N (g*tau N*g⁻¹) := by
  have det := g.det_coe
  rw [Matrix.det_fin_two] at det
  simp only [principal,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [tau]
  refine ⟨⟨-g 0 0*g 1 0,?_⟩,⟨g 0 0^2,?_⟩,⟨-g 1 0^2,?_⟩,⟨g 0 0*g 1 0,?_⟩⟩
  · linear_combination det
  · ring
  · ring
  · linear_combination det

def slice (f : Form) (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) (x : ℝ) :=
  f (g • point x y hy : ℍ)

theorem periodic {N : ℕ} {f : Form} (hf : invariant N f) (g : SL(2, ℤ))
    {y : ℝ} (hy : 0 < y) : Function.Periodic (slice f g hy) N := by
  intro x
  have he : point (x+N) y hy = tau N • point x y hy := by
    apply UpperHalfPlane.ext
    rw [action]
    simp [tau]
    apply Complex.ext <;> simp [point]
  have ht := hf _ (normal_translate g N) (g • point x y hy)
  rw [mul_smul, inv_smul_smul, mul_smul] at ht
  unfold slice
  rw [he]
  exact ht

theorem slice_cont {f : Form} (hf : smooth f) (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    Continuous (slice f g hy) := by
  have h : Continuous (fun x : ℝ => point x y hy) := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ?_
    change Continuous (fun x : ℝ => (⟨x,y⟩:ℂ))
    exact Complex.continuous_ofReal.add (continuous_const (y:= (y:ℂ)*Complex.I)) |>.congr
      (by intro x; apply Complex.ext <;> simp)
  have h' : Continuous (fun x : ℝ => ((g • point x y hy : ℍ):ℂ)) := by
    exact UpperHalfPlane.continuous_coe.comp (h.const_smul (g.mapGL ℝ))
  exact hf.continuousOn.comp_continuous h' (fun x => (g • point x y hy : ℍ).im_pos)

def vanish (M : ℕ) (f : Form) :=
  ∀ (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y),
    (∫ x in (0:ℝ)..(M:ℝ), slice f g hy x) = 0

theorem vanish_scale {N : ℕ} (hn : 0 < N) {f : Form} (hs : smooth f)
    (hf : invariant N f) (hv : vanish N f) : vanish (N^2) (rescale N f) := by
  intro g y hy
  obtain ⟨h,s,t,j,hp,he,ha⟩ := affine hn g
  have hY := mul_pos hp hy
  let v := slice f h hY
  have pv : Function.Periodic v (N:ℝ) := periodic hf h hY
  have cv : Continuous v := slice_cont hs h hY
  have hv0 : (∫ x in (0:ℝ)..(N:ℝ), v x) = 0 := hv h _ hY
  have eq : slice (rescale N f) g hy = fun x => v (s*x+t) := by
    funext x
    unfold slice rescale
    rw [ha x y hy hY]
    rfl
  rw [eq, intervalIntegral.integral_comp_mul_add v hp.ne', mul_zero,zero_add,he,add_comm _ t,
    pv.intervalIntegral_add_zsmul_eq j t cv.intervalIntegrable, pv.intervalIntegral_add_eq t 0,
    zero_add,hv0,smul_zero,smul_zero]

def datum (M : ℕ) (f : Form) (r : ℝ) : Prop :=
  smooth f ∧ (∃ z : ℍ, f z ≠ 0) ∧ eigen f r ∧
    (∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C) ∧ vanish M f

def principalForm (N : ℕ) (f : Form) (r : ℝ) := datum N f r ∧ invariant N f
def oneForm (M : ℕ) (f : Form) (r : ℝ) := datum M f r ∧
  ∀ g : SL(2, ℤ), gammaOne M g → ∀ z : ℍ, f (g • z : ℍ) = f z

theorem rescale_cusp {N : ℕ} (hn : 0 < N) {f : Form} {r : ℝ}
    (h : principalForm N f r) : oneForm (N^2) (rescale N f) r := by
  obtain ⟨⟨hs,hz,he,⟨C,hC⟩,hv⟩,hi⟩ := h
  exact ⟨⟨smooth_scale hs hn,nz_scale hz hn,eigen_scale hs he hn,
    ⟨C,fun z => hC (dilate hn z)⟩,vanish_scale hn hs hi hv⟩,change_level hn hi⟩
end Lift
end Fill

