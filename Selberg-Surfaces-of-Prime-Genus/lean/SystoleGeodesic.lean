import SystoleCover
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Hyperbolic geodesic segments

A real translation followed by inversion sends the semicircle through
two points to a vertical line. Logarithmic height gives its arclength
coordinate. In particular the metric variation of the segment equals
the distance between its endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Topology UpperHalfPlane Real Matrix
open scoped unitInterval ENNReal MatrixGroups
namespace Selberg.Sys

def vertical (a t : ℝ) : ℍ := ⟨⟨a,exp t⟩,exp_pos _⟩

lemma vertical_iso (a : ℝ) : Isometry (vertical a) := isometry_vertical_line a

lemma vertical_log (z : ℍ) : vertical z.re (log z.im) = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [vertical, Real.exp_log z.im_pos]

def invert : ℍ ≃ᵢ ℍ where
  toFun z := ModularGroup.S • z
  invFun z := ModularGroup.S⁻¹ • z
  left_inv := inv_smul_smul ModularGroup.S
  right_inv := smul_inv_smul ModularGroup.S
  isometry_toFun := by
    let g : SL(2,ℝ) := SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S
    have h : (fun z : ℍ => ModularGroup.S • z) = (fun z : ℍ => g • z) := by
      funext z
      rw [UpperHalfPlane.ext_iff,coe_specialLinearGroup_apply,coe_specialLinearGroup_apply]
      simp [g]
    rw [h]
    exact isometry_smul _ _

def shift (a : ℝ) : ℍ ≃ᵢ ℍ where
  toFun z := a +ᵥ z
  invFun z := (-a) +ᵥ z
  left_inv z := neg_vadd_vadd a z
  right_inv z := vadd_neg_vadd a z
  isometry_toFun := isometry_real_vadd a

lemma verticalize (z : ℍ) {c r : ℝ} (hr : 0 < r)
    (he : (z.re - c)^2 + z.im^2 = r^2) :
    (((shift (r-c)).trans invert) z).re = -1 / (2*r) := by
  let w := (r-c) +ᵥ z
  change (ModularGroup.S • w).re = _
  rw [modular_S_smul,mk_re,Complex.inv_re,Complex.normSq_neg,Complex.neg_re,
    Complex.normSq_apply,coe_re,coe_im]
  have hw : w.re*w.re + w.im*w.im = 2*r*w.re := by
    simp only [w,vadd_re,vadd_im]
    linear_combination he
  have hrw : 0 < w.re := by
    simp only [w,vadd_re]
    nlinarith [sq_pos_of_pos z.im_pos]
  rw [hw]
  field_simp

theorem common_vertical (z w : ℍ) : ∃ f : ℍ ≃ᵢ ℍ, (f z).re = (f w).re := by
  by_cases h : z.re = w.re
  · exact ⟨IsometryEquiv.refl _,h⟩
  let c := (z.re^2 + z.im^2 - w.re^2 - w.im^2)/(2*(z.re-w.re))
  let r := Real.sqrt ((z.re-c)^2+z.im^2)
  have hp : 0 < (z.re-c)^2 + z.im^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have he : (z.re-c)^2+z.im^2 = r^2 := (Real.sq_sqrt hp.le).symm
  have hc : c * (2 * (z.re-w.re)) = z.re^2 + z.im^2 - w.re^2 - w.im^2 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))
  have he' : (w.re-c)^2+w.im^2 = r^2 := by linear_combination he + hc
  exact ⟨_, (verticalize z hr he).trans (verticalize w hr he').symm⟩

theorem common_line (z w : ℍ) :
    ∃ (f : ℝ → ℍ) (a b : ℝ), Isometry f ∧ f a = z ∧ f b = w := by
  obtain ⟨g,hg⟩ := common_vertical z w
  refine ⟨g.symm ∘ vertical (g z).re,log (g z).im,log (g w).im,
    g.symm.isometry.comp (vertical_iso _),?_,?_⟩
  · rw [Function.comp_apply,vertical_log,g.symm_apply_apply]
  · rw [Function.comp_apply,hg,vertical_log,g.symm_apply_apply]

def Segment (u : C(unitInterval,ℍ)) : Prop :=
  ∀ s t : unitInterval, s ≤ t → dist (u t) (u s) = dist (u 1) (u 0)*((t : ℝ)-s)

theorem segment_exists (z w : ℍ) : ∃ u, Segment u ∧ u 0 = z ∧ u 1 = w := by
  obtain ⟨f,a,b,hf,rfl,rfl⟩ := common_line z w
  let u : C(unitInterval,ℍ) :=
    ⟨fun t => f (a+(b-a)*(t : ℝ)), hf.continuous.comp (by fun_prop)⟩
  have h0 : u 0 = f a := by simp [u]
  have h1 : u 1 = f b := by simp [u]
  refine ⟨u,?_,h0,h1⟩
  intro s t hst
  rw [h1,h0]
  change dist (f _) (f _) = _
  rw [hf.dist_eq,hf.dist_eq,Real.dist_eq,Real.dist_eq,
    show a+(b-a)*(t:ℝ)-(a+(b-a)*(s:ℝ)) = (b-a)*((t : ℝ)-s) by ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))]

theorem Segment.variation {u : C(unitInterval,ℍ)} (hu : Segment u) :
    eVariationOn u univ = ENNReal.ofReal (dist (u 1) (u 0)) := by
  refine le_antisymm ?_ ?_
  · apply iSup_le
    rintro ⟨n,t,ht,_⟩
    calc
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, dist (u (t (i+1))) (u (t i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
        exact Finset.sum_congr rfl fun _ _ => edist_dist _ _
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        simp_rw [hu _ _ (ht (Nat.le_succ _))]
        rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => (t i : ℝ))]
        exact mul_le_of_le_one_right dist_nonneg (by linarith [(t n).property.2,(t 0).property.1])
  · rw [← edist_dist]
    exact eVariationOn.edist_le _ (mem_univ _) (mem_univ _)

end Selberg.Sys
