import SlashBase
import SlashLaplace
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

def mob (g : SL(2,ℤ)) (z : ℂ) :=
  ((g 0 0:ℂ)*z + (g 0 1:ℂ))/((g 1 0:ℂ)*z+(g 1 1:ℂ))

theorem mob_eq (g : SL(2,ℤ)) (z : ℍ) : mob g z = ((g • z : ℍ):ℂ) :=
  (action g z).symm

theorem mob_an (g : SL(2,ℤ)) (z : ℍ) : AnalyticAt ℂ (mob g) (z:ℂ) := by
  apply AnalyticAt.div (by fun_prop) (by fun_prop)
  exact denom g z

theorem mob_deriv (g : SL(2,ℤ)) (z : ℍ) :
    HasDerivAt (mob g) ((((g 1 0:ℂ)*z+(g 1 1:ℂ))^2)⁻¹) (z:ℂ) := by
  have hd := g.det_coe
  rw [det_fin_two] at hd
  have hc : (g 0 0:ℂ)*(g 1 1:ℂ)-(g 0 1:ℂ)*(g 1 0:ℂ) = 1 := by exact_mod_cast hd
  have lin (a b : ℂ) : HasDerivAt (fun t : ℂ => a*t+b) a (z:ℂ) := by
    simpa using ((hasDerivAt_id' (z:ℂ)).const_mul a).add_const b
  have h := (lin (g 0 0) (g 0 1)).fun_div (lin (g 1 0) (g 1 1)) (denom g z)
  rw [show (g 0 0:ℂ)*((g 1 0:ℂ)*z+g 1 1) - ((g 0 0:ℂ)*z+g 0 1)*g 1 0 = 1 by
      linear_combination hc, one_div] at h
  exact h

theorem smooth_pull (g : SL(2,ℤ)) {f : Form} (hs : smooth f) : smooth (f ∘ mob g) := by
  have he (z : ℂ) (hz : z ∈ H) : mob g z ∈ H := by
    let w : ℍ := ⟨z,hz⟩
    change mob g (w:ℂ) ∈ H
    rw [mob_eq]
    exact (g • w : ℍ).im_pos
  apply ContDiffOn.comp hs _ he
  exact fun z hz => ((mob_an g ⟨z,hz⟩).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

theorem eigen_pull (g : SL(2,ℤ)) {f : Form} (hs : smooth f) (he : eigen f μ) :
    eigen (f ∘ mob g) μ := by
  intro z
  have hh : mob g (z:ℂ) ∈ H := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have hf : ContDiffAt ℝ 2 f (mob g z) :=
    (hs.contDiffAt (openH.mem_nhds hh)).of_le (by simp)
  rw [hol_laplace hf (mob_an g z) (mob_deriv g z), Function.comp_apply,mob_eq]
  rw [← he (g • z)]
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_inv,
    map_pow, Complex.ofReal_inv, Complex.ofReal_pow,Complex.ofReal_div]
  ring

theorem pull {f : Form} {d : (ZMod M)ˣ} {g : SL(2,ℤ)}
    (hg : Rep d g) (hf : oneForm M f μ) : oneForm M (f ∘ mob g) μ := by
  obtain ⟨⟨hs,⟨z,hz⟩,he,⟨C,hb⟩,hv⟩,hi⟩ := hf
  refine ⟨⟨smooth_pull g hs,⟨g⁻¹ • z,?_⟩, eigen_pull g hs he,⟨C,?_⟩,?_⟩,?_⟩
  · simpa only [Function.comp_apply,mob_eq,smul_inv_smul] using hz
  · intro w
    rw [Function.comp_apply,mob_eq]
    exact hb _
  · intro a y hy
    have hh : slice (f ∘ mob g) a hy = slice f (g*a) hy := by
      funext x
      rw [slice,Function.comp_apply,mob_eq,slice,mul_smul]
    rw [hh]
    exact hv (g*a) _ _
  · intro a ha w
    have hr : Rep d (g*a) := by simpa using hg.mul (gamma_iff.mp ha)
    have h := hi _ (hr.same hg) (g • w)
    simpa only [Function.comp_apply,mob_eq,mul_smul,inv_smul_smul] using h

end Fill.Lift.Slash
