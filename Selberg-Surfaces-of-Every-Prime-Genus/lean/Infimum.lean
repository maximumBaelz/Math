import Variational
import Jets
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open MeasureTheory
namespace Q
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An area density relative to the coordinate measure. -/
structure Area (μ : Measure Ω) where
  w : Ω → ℝ
  pos : ∀ x, 0 < w x
  finite : Integrable w μ
  mass : 0 < ∫ x, w x ∂μ

abbrev Frame (Ω : Type*) := (p : Ω) → Axes p
def grad (a : Frame Ω) (u : Ω → ℝ) (x : Ω) :=
  (deriv (u ∘ (a x).x) 0)^2 + (deriv (u ∘ (a x).y) 0)^2

def energy (a : Frame Ω) (d : Area μ) (u : Ω → ℝ) :=
  ∫ x, (grad a u x / d.w x) * d.w x ∂μ

def mass2 (d : Area μ) (u : Ω → ℝ) := ∫ x, d.w x * (u x)^2 ∂μ
def mean (d : Area μ) (u : Ω → ℝ) := (∫ x, d.w x * u x ∂μ) / ∫ x, d.w x ∂μ
def translate (u : Ω → ℝ) (c : ℝ) := fun x => u x - c

theorem conformal (a : Frame Ω) (d : Area μ) (u : Ω → ℝ) :
    energy a d u = ∫ x, grad a u x ∂μ := by
  apply integral_congr_ae
  exact Eventually.of_forall fun x => div_mul_cancel₀ _ (d.pos x).ne'

omit [MeasurableSpace Ω] in
theorem unchanged (a : Frame Ω) (u : Ω → ℝ) (c : ℝ) :
    grad a (translate u c) = grad a u := by
  funext x
  unfold grad
  have h (l : ℝ → Ω) : deriv (translate u c ∘ l) 0 = deriv (u ∘ l) 0 :=
    deriv_sub_const (f := u ∘ l) c
  rw [h,h]

structure Test (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) (u : Ω → ℝ) : Prop where
  mem : u ∈ P
  regX : ∀ x, DifferentiableAt ℝ (u ∘ (a x).x) 0
  regY : ∀ x, DifferentiableAt ℝ (u ∘ (a x).y) 0
  dir : Integrable (grad a u) μ
  integrable : Integrable (fun x => d.w x * u x) μ
  square : Integrable (fun x => d.w x * (u x)^2) μ
  zero : ∫ x, d.w x * u x ∂μ = 0
  norm : 0 < mass2 d u

def quotients (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) : Set ℝ :=
  {r | ∃ u, Test d a P u ∧ energy a d u / mass2 d u = r}

def gap (d : Area μ) (a : Frame Ω) (P : Set (Ω → ℝ)) := sInf (quotients d a P)

variable {d e : Area μ} {a : Frame Ω} {P R : Set (Ω → ℝ)} {u : Ω → ℝ}

theorem quotients_nn (r : ℝ) (h : r ∈ quotients d a P) : 0 ≤ r := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [conformal]
  exact div_nonneg (integral_nonneg fun x => by unfold grad; positivity) hv.norm.le

theorem by_definition (h : Test d a P u) : gap d a P * mass2 d u ≤ energy a d u := by
  apply (le_div_iff₀ h.norm).mp
  exact csInf_le ⟨0,fun r hr => quotients_nn r hr⟩ ⟨u,h,rfl⟩

theorem center (h : Test d a P u) (c : ℝ) :
    mass2 d u ≤ mass2 d (translate u c) := by
  have h1 := h.integrable.mul_const (2*c)
  have h2 := d.finite.mul_const (c^2)
  have eq : (fun x => d.w x * translate u c x ^ 2) =
      (fun x => (d.w x * u x ^ 2 - (d.w x * u x) * (2*c)) + d.w x * c^2) := by
    funext x
    unfold translate
    ring
  have hi : Integrable (fun x => d.w x * u x ^ 2 - (d.w x * u x)*(2*c)) μ :=
    h.square.sub h1
  rw [mass2,mass2,eq,integral_add hi h2,integral_sub h.square h1,
    integral_mul_const,h.zero,integral_mul_const,zero_mul,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg d.mass.le (sq_nonneg _))

theorem recentre (d : Area μ) (u : Ω → ℝ) (hi : Integrable (fun x => d.w x*u x) μ) :
    ∫ x, d.w x * translate u (mean d u) x ∂μ = 0 := by
  unfold translate
  simp_rw [mul_sub]
  rw [integral_sub hi (d.finite.mul_const _),integral_mul_const,mean,
    mul_div_cancel₀ _ d.mass.ne',sub_self]

theorem test_on_cusp (h : Test d a P u) {m : ℝ} (hm : 0 < m)
    (ratio : ∀ x, m*d.w x ≤ e.w x)
    (extension : ∀ c, translate u c ∈ R)
    (meas : AEStronglyMeasurable u μ) (bounded : ∃ B, ∀ x, ‖u x‖ ≤ B) :
    ∃ v, Test e a R v ∧ energy a d u = energy a e v ∧ m*mass2 d u ≤ mass2 e v := by
  obtain ⟨B,hB⟩ := bounded
  let c := mean e u
  let v := translate u c
  have hi := e.finite.mul_bdd meas (Eventually.of_forall hB)
  have vm : AEStronglyMeasurable v μ := meas.sub aestronglyMeasurable_const
  have hb (x : Ω) : ‖v x‖ ≤ B + ‖c‖ :=
    (norm_sub_le (u x) c).trans (add_le_add_left (hB x) _)
  have vs : Integrable (fun x => e.w x * v x ^ 2) μ := by
    apply e.finite.mul_bdd (c := (B+‖c‖)^2) (g := fun x => v x ^ 2) (vm.pow 2)
    exact Eventually.of_forall fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
  have hl : m*mass2 d u ≤ mass2 e v := by
    apply (mul_le_mul_of_nonneg_left (center h c) hm.le).trans
    rw [mass2,mass2,← integral_const_mul]
    apply integral_mono_of_nonneg _ vs
    · exact Eventually.of_forall fun x => by
        change m*(d.w x*v x^2) ≤ e.w x*v x^2
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ratio x) (sq_nonneg _)
    · exact Eventually.of_forall fun x => mul_nonneg hm.le
        (mul_nonneg (d.pos x).le (sq_nonneg _))
  have hg : grad a v = grad a u := unchanged a u c
  exact ⟨v, ⟨extension c, fun x => (h.regX x).sub_const c, fun x => (h.regY x).sub_const c,
    hg.symm ▸ h.dir, e.finite.mul_bdd vm (Eventually.of_forall hb), vs, recentre e u hi,
    (mul_pos hm h.norm).trans_le hl⟩, by rw [conformal,conformal,hg],hl⟩

/-- The two spectra are defined by infima. Neither needs to attain its infimum. -/
theorem compare_infima {m : ℝ} (hm : 0 < m) (ratio : ∀ x, m*d.w x ≤ e.w x)
    (nonempty : (quotients d a P).Nonempty)
    (extension : ∀ u ∈ P, ∀ c, translate u c ∈ R)
    (regular : ∀ u ∈ P, AEStronglyMeasurable u μ ∧ ∃ B, ∀ x, ‖u x‖ ≤ B) :
    m * gap e a R ≤ gap d a P := by
  apply le_csInf nonempty
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨vm,vb⟩ := regular v hv.mem
  obtain ⟨w,hw,he,hn⟩ := test_on_cusp hv hm ratio (extension v hv.mem) vm vb
  apply (le_div_iff₀ hv.norm).mpr
  have hg : 0 ≤ gap e a R := Real.sInf_nonneg quotients_nn
  rw [he,mul_comm m,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hn hg).trans (by_definition hw)

end Q
end Fill

