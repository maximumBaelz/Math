import SobolevGraphClosure

/-! Linearity of weighted graphs, before and after completion. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace Fill.Q.Sobolev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : Area μ} {a : Frame Ω} {u v : Ω → ℝ} {p q : Triple μ}

theorem Represents.zero (d : Area μ) (a : Frame Ω) : Represents d a 0 0 := by
  refine ⟨fun _ => differentiableAt_const _, fun _ => differentiableAt_const _, ?_, ?_, ?_⟩
  all_goals
    apply (Lp.coeFn_zero ℝ 2 μ).trans
    apply Eventually.of_forall
    intro x
    simp [weighted,dx,dy,Function.comp_def]

theorem Represents.add (hp : Represents d a u p) (hq : Represents d a v q) :
    Represents d a (u + v) (p + q) := by
  refine ⟨fun x => (hp.regX x).add (hq.regX x), fun x => (hp.regY x).add (hq.regY x),
    ?_, ?_, ?_⟩
  · apply ((Lp.coeFn_add p.1 q.1).trans (hp.value.add hq.value)).trans
    exact Eventually.of_forall fun x => by simp only [Pi.add_apply, weighted, mul_add]
  · apply ((Lp.coeFn_add p.2.1 q.2.1).trans (hp.horiz.add hq.horiz)).trans
    exact Eventually.of_forall fun x => (deriv_add (hp.regX x) (hq.regX x)).symm
  · apply ((Lp.coeFn_add p.2.2 q.2.2).trans (hp.vert.add hq.vert)).trans
    exact Eventually.of_forall fun x => (deriv_add (hp.regY x) (hq.regY x)).symm

theorem Represents.smul (hp : Represents d a u p) (c : ℝ) :
    Represents d a (c • u) (c • p) := by
  refine ⟨fun x => (hp.regX x).const_smul c, fun x => (hp.regY x).const_smul c,
    ?_, ?_, ?_⟩
  · apply (Lp.coeFn_smul c p.1).trans
    filter_upwards [hp.value] with x hx
    rw [Pi.smul_apply, hx, weighted, weighted, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  · apply (Lp.coeFn_smul c p.2.1).trans
    filter_upwards [hp.horiz] with x hx
    rw [Pi.smul_apply, hx]
    exact (deriv_const_smul c (hp.regX x)).symm
  · apply (Lp.coeFn_smul c p.2.2).trans
    filter_upwards [hp.vert] with x hx
    rw [Pi.smul_apply, hx]
    exact (deriv_const_smul c (hp.regY x)).symm

def smoothSubmodule (d : Area μ) (a : Frame Ω) (S : Submodule ℝ (Ω → ℝ)) :
    Submodule ℝ (Triple μ) where
  carrier := smoothGraph d a S
  zero_mem' := ⟨0,S.zero_mem,Represents.zero d a,inner_zero_right _⟩
  add_mem' := by
    rintro p q ⟨u,hu,hp,hm⟩ ⟨v,hv,hq,hn⟩
    refine ⟨_,S.add_mem hu hv,hp.add hq,?_⟩
    change ⟪root d,p.1 + q.1⟫ = 0
    rw [inner_add_right, hm, hn, zero_add]
  smul_mem' := by
    rintro c p ⟨u,hu,hp,hm⟩
    refine ⟨_,S.smul_mem c hu,hp.smul c,?_⟩
    change ⟪root d,c • p.1⟫ = 0
    rw [real_inner_smul_right, hm, mul_zero]

def completedSubmodule (d : Area μ) (a : Frame Ω) (S : Submodule ℝ (Ω → ℝ)) :
    Submodule ℝ (Triple μ) := (smoothSubmodule d a S).topologicalClosure

theorem completedSubmodule_coe (d : Area μ) (a : Frame Ω) (S : Submodule ℝ (Ω → ℝ)) :
    (completedSubmodule d a S : Set (Triple μ)) = H1 d a S :=
  Submodule.topologicalClosure_coe _

end Fill.Q.Sobolev
