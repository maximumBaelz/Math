import Hecke
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
namespace Lift

def principal (N : ℕ) (g : SL(2, ℤ)) : Prop :=
  (N:ℤ) ∣ g 0 0-1 ∧ (N:ℤ) ∣ g 0 1 ∧ (N:ℤ) ∣ g 1 0 ∧ (N:ℤ) ∣ g 1 1-1
def gammaOne (M : ℕ) (g : SL(2, ℤ)) : Prop :=
  (M:ℤ) ∣ g 0 0-1 ∧ (M:ℤ) ∣ g 1 0 ∧ (M:ℤ) ∣ g 1 1-1

def rescale (N : ℕ) (f : Form) : Form := fun z => f (N*z)
def dilate {N : ℕ} (hn : 0 < N) (z : ℍ) : ℍ :=
  ⟨(N:ℂ)*z, by simp; exact mul_pos (by positivity) z.im_pos⟩

theorem action (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0:ℂ)*z + (g 0 1:ℂ))/((g 1 0:ℂ)*z+(g 1 1:ℂ)) := by
  rw [coe_specialLinearGroup_apply]
  simp

theorem conjugate {N : ℕ} (hn : 0 < N) (g : SL(2, ℤ)) (hg : gammaOne (N^2) g) :
    ∃ h : SL(2, ℤ), principal N h ∧ ∀ z : ℍ,
      (N:ℂ)*((g • z : ℍ):ℂ) = ((h • dilate hn z : ℍ):ℂ) := by
  obtain ⟨ha,hc,hd⟩ := hg
  rw [Nat.cast_pow] at ha hc hd
  obtain ⟨r,hr⟩ := hc
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  let h : SL(2, ℤ) := ⟨!![g 0 0, (N:ℤ)*g 0 1; (N:ℤ)*r, g 1 1], by
    simp [det_fin_two]
    rw [hr] at hdet
    linear_combination hdet⟩
  have dvd : (N:ℤ) ∣ (N:ℤ)^2 := dvd_pow_self _ (by norm_num)
  refine ⟨h, ⟨dvd.trans ha, ⟨_,rfl⟩, ⟨_,rfl⟩, dvd.trans hd⟩, ?_⟩
  intro z
  rw [action,action,hr]
  simp [h,dilate]
  ring

def invariant (N : ℕ) (f : Form) :=
  ∀ g : SL(2, ℤ), principal N g → ∀ z : ℍ, f (g • z : ℍ) = f z

theorem change_level {N : ℕ} (hn : 0 < N) {f : Form} (hf : invariant N f)
    (g : SL(2, ℤ)) (hg : gammaOne (N^2) g) (z : ℍ) :
    rescale N f (g • z : ℍ) = rescale N f z := by
  obtain ⟨h,hh,e⟩ := conjugate hn g hg
  unfold rescale
  rw [e, hf h hh]
  rfl

def H : Set ℂ := {z | 0 < z.im}
def smooth (f : Form) := ContDiffOn ℝ ∞ f H
def eigen (f : Form) (μ : ℝ) :=
  ∀ z : ℍ, -((z.im:ℂ)^2) * (Δ f) z = (μ:ℂ) * f z

theorem openH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem smooth_scale {f : Form} (hf : smooth f) {N : ℕ} (hn : 0 < N) :
    smooth (rescale N f) := by
  apply ContDiffOn.comp (f := fun z : ℂ => (N:ℂ)*z) hf (by fun_prop)
  exact fun z hz => (dilate hn ⟨z,hz⟩).im_pos

theorem lap_scale {f : Form} (hf : smooth f) {N : ℕ} (hn : 0 < N) (z : ℍ) :
    (Δ (rescale N f)) z = (N:ℂ)^2 * (Δ f) (dilate hn z) := by
  let l := (N:ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hl (w : ℂ) : l w = (N:ℂ)*w := by simp [l, Complex.real_smul]
  have ho := openH.preimage l.continuous
  have hz : l z ∈ H := by rw [hl]; exact (dilate hn z).im_pos
  have iter := l.iteratedFDerivWithin_comp_right (i := 2) hf openH.uniqueDiffOn
    ho.uniqueDiffOn hz (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ ho (show (z:ℂ) ∈ l ⁻¹' H from hz),
      iteratedFDerivWithin_of_isOpen _ openH hz] at iter
  have e : rescale N f = f ∘ l := by funext w; simp [rescale,hl]
  have h (v : Fin 2 → ℂ) :
      iteratedFDeriv ℝ 2 (rescale N f) z v =
        (N:ℂ)^2 * iteratedFDeriv ℝ 2 f (dilate hn z) v := by
    rw [e,iter,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have he := (iteratedFDeriv ℝ 2 f (l z)).map_smul_univ (fun _ => (N:ℝ)) v
    simpa [l,dilate,Complex.real_smul] using he
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h,mul_add]

theorem eigen_scale {f : Form} {μ : ℝ} (hf : smooth f) (he : eigen f μ)
    {N : ℕ} (hn : 0 < N) : eigen (rescale N f) μ := by
  intro z
  rw [lap_scale hf hn, rescale]
  have hi : (dilate hn z).im = (N:ℝ)*z.im := by
    change ((N:ℂ)*(z:ℂ)).im = _
    simp
  have h := he (dilate hn z)
  rw [hi, Complex.ofReal_mul, Complex.ofReal_natCast] at h
  change -((z.im:ℂ)^2) * ((N:ℂ)^2 * (Δ f) (dilate hn z)) = (μ:ℂ)*f (dilate hn z)
  rw [← h]
  ring

theorem nz_scale {f : Form} (hf : ∃ z : ℍ, f z ≠ 0) {N : ℕ} (hn : 0 < N) :
    ∃ z : ℍ, rescale N f z ≠ 0 := by
  obtain ⟨z,hz⟩ := hf
  have hp : 0 < ((z:ℂ) / N).im := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]
    exact div_pos z.im_pos (by positivity)
  exact ⟨⟨_,hp⟩,by rw [rescale,coe_mk,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (N:ℂ) ≠ 0)]; exact hz⟩

end Lift
end Fill

