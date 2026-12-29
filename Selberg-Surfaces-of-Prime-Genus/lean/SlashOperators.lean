import SlashPull
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

namespace Base
attribute [local instance] grp vec finite
variable (B : Base M μ)

theorem pull_exists (d : (ZMod M)ˣ) (v : B.V) :
    ∃ w : B.V, ∀ z : ℍ, B.form w z = B.form v (Slash.repr d • z : ℍ) := by
  by_cases h : v = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨w,hw⟩ := B.complete _ (pull (repr_spec d) (B.cusp v h))
  exact ⟨w, fun z => by simpa only [Function.comp_apply,mob_eq] using hw z⟩

def opD (d : (ZMod M)ˣ) : Module.End ℂ B.V where
  toFun v := (B.pull_exists d v).choose
  map_add' x y := by
    apply B.ext_on
    intro z
    refine Eq.trans ((B.pull_exists d (x+y)).choose_spec z) ?_
    simp only [map_add, Pi.add_apply, (B.pull_exists d x).choose_spec,
      (B.pull_exists d y).choose_spec]
  map_smul' t v := by
    apply B.ext_on
    intro z
    refine Eq.trans ((B.pull_exists d (t • v)).choose_spec z) ?_
    simp only [RingHom.id_apply, map_smul, Pi.smul_apply, (B.pull_exists d v).choose_spec]

theorem opD_act {d : (ZMod M)ˣ} {g : SL(2,ℤ)} (hg : Rep d g) (v : B.V) (z : ℍ) :
    B.form (B.opD d v) z = B.form v (g • z : ℍ) :=
  ((B.pull_exists d v).choose_spec z).trans (B.same (repr_spec d) hg v z)

def D : (ZMod M)ˣ →* Module.End ℂ B.V where
  toFun := B.opD
  map_one' := by
    apply LinearMap.ext
    intro v
    apply B.ext_on
    intro z
    rw [B.opD_act one_rep,one_smul]
    rfl
  map_mul' d e := by
    apply LinearMap.ext
    intro v
    apply B.ext_on
    intro z
    have hh : Rep (d*e) (Slash.repr e*Slash.repr d) := by
      rw [mul_comm d e]
      exact (repr_spec e).mul (repr_spec d)
    rw [B.opD_act hh,Module.End.mul_apply,B.opD_act (repr_spec d),
      B.opD_act (repr_spec e),mul_smul]

theorem act {d : (ZMod M)ˣ} {g : SL(2,ℤ)} (hg : Rep d g) (v : B.V) (z : ℍ) :
    B.form (B.D d v) z = B.form v (g • z : ℍ) := B.opD_act hg v z

theorem slash (g : SL(2,ℤ)) (hg : (M:ℤ) ∣ g 1 0) :
    ∃ d : (ZMod M)ˣ, (d:ZMod M) = ((g 1 1 : ℤ):ZMod M) ∧
    ∀ v (z : ℍ), B.form v (g • z : ℍ) = B.form (B.D d v) z := by
  obtain ⟨d,hd⟩ := rep_of_c g hg
  exact ⟨d,hd.dval.symm,fun v z => (B.act hd v z).symm⟩

end Base
end Fill.Lift.Slash
