import SplitBranch
import TwistedRegular

/-! Each triangular pullback has zero constant term over the enlarged
period l*M. After adding the branches, Γ₁ invariance shortens it back to M. -/
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

private theorem change_line (l : Good M) (i : Option (Fin l.val)) :
    ∃ (s t : ℝ) (j : ℤ), 0 < s ∧ s*((l.val*M:ℕ):ℝ) = j • (M:ℝ) ∧
      ∀ x y (hy : 0 < y) (hs : 0 < s*y),
        branchAt l i (point x y hy) = point (s*x+t) (s*y) hs := by
  have hp : 0 < (l.val:ℝ) := by exact_mod_cast l.property.1.pos
  have pt (x y : ℝ) (hy : 0 < y) : (point x y hy:ℂ) = (x:ℂ)+(y:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [point]
  cases i with
  | none =>
    refine ⟨l.val,0,(l.val:ℤ)^2,hp,?_,?_⟩
    · rw [zsmul_eq_mul]
      push_cast
      ring
    intro x y hy hs
    apply UpperHalfPlane.ext
    change (l.val:ℂ)*(point x y hy:ℂ) = _
    rw [pt,pt]
    push_cast
    ring
  | some b =>
    refine ⟨1/l.val, (b.val:ℝ)/l.val,1,by positivity,?_,?_⟩
    · rw [one_smul,Nat.cast_mul]
      field_simp
    intro x y hy hs
    apply UpperHalfPlane.ext
    change ((point x y hy:ℂ)+b.val)/l.val = _
    rw [pt,pt]
    push_cast
    simp only [div_eq_mul_inv]
    ring

theorem short_period (l : Good M) {f : Form} (hs : smooth f)
    (hv : vanish (l.val*M) f)
    (hi : ∀ g : SL(2,ℤ), gammaOne M g → ∀ z : ℍ, f (g • z : ℍ) = f z) :
    vanish M f := by
  have hp : invariant M f :=
    fun g h => hi g ⟨h.1,h.2.2.1,h.2.2.2⟩
  intro g y hy
  have he := (periodic hp g hy).intervalIntegral_add_zsmul_eq (l.val:ℤ) 0
    (slice_cont hs g hy).intervalIntegrable
  rw [zero_add, zero_add, zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, hv g y hy,
    zsmul_eq_mul, Int.cast_natCast] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr l.property.1.ne_zero)

namespace Base
variable (B : Base M μ)

theorem vanish_branch (l : Good M) (i : Option (Fin l.val)) (v : B.V) (f : Form)
    (hf : ∀ z : ℍ, f z = B.form v (branchAt l i z)) : vanish (l.val*M) f := by
  intro g y hy
  obtain ⟨h,j,_,e⟩ := exists_split l i g
  obtain ⟨s,t,k,hp,ek,hst⟩ := change_line l j
  have hY := mul_pos hp hy
  let w := slice (B.form v) h hY
  have hi : Lift.invariant M (B.form v) :=
    fun γ hγ => B.invariant v γ ⟨hγ.1,hγ.2.2.1,hγ.2.2.2⟩
  have hw : Function.Periodic w (M:ℝ) := periodic hi h hY
  have cw : Continuous w := slice_cont (B.regularAt v).sm h hY
  have hw0 : (∫ x in (0:ℝ)..(M:ℝ), w x) = 0 := (B.regularAt v).cusp h _ hY
  have eq : slice f g hy = fun x => w (s*x+t) := by
    funext x
    unfold slice
    rw [hf, e, hst x y hy hY]
    rfl
  rw [eq, intervalIntegral.integral_comp_mul_add w hp.ne', mul_zero, zero_add,
    ek, add_comm _ t, hw.intervalIntegral_add_zsmul_eq k t cw.intervalIntegrable,
    hw.intervalIntegral_add_eq t 0, zero_add, hw0, smul_zero, smul_zero]

theorem big_regular (l : Good M) (v : B.V) :
    RegularAt (l.val*M) μ (rescale l.val (B.form v)) := by
  have h := B.regularAt v
  obtain ⟨C,hC⟩ := h.bd
  exact ⟨smooth_scale h.sm l.property.1.pos, eigen_scale h.sm h.eig l.property.1.pos,
    ⟨C,fun z => hC (dilate l.property.1.pos z)⟩, B.vanish_branch l none v _ (fun z => rfl)⟩

theorem small_regular (l : Good M) (v : B.V) (b : ℕ) (hb : b < l.val) :
    RegularAt (l.val*M) μ (lower l b (B.form v)) := by
  have h := B.regularAt v
  obtain ⟨C,hC⟩ := h.bd
  exact ⟨lower_smooth l b h.sm, lower_eigen l b h.sm h.eig,
    ⟨C,fun z => hC (branch l b z)⟩,
    B.vanish_branch l (some ⟨b,hb⟩) v _ (fun z => rfl)⟩

end Base
end Fill.Lift.Slash
