import TwistedRegular
/-! The actual eigenspace, with no degrees of freedom from arbitrary
extensions below the real axis. A finite-dimensionality hypothesis on
this submodule suffices to construct the Base data. -/
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill.Lift.Slash
open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
variable {M : ℕ} {μ : ℝ}

def eigenspace (M : ℕ) (μ : ℝ) : Submodule ℂ Form where
  carrier := {f | RegularAt M μ f ∧
    (∀ g : SL(2,ℤ), gammaOne M g → ∀ z : ℍ, f (g • z : ℍ) = f z) ∧
    ∀ z : ℂ, z ∉ H → f z = 0}
  zero_mem' := ⟨RegularAt.zero,fun _ _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,if',zf⟩ ⟨hg,ig,zg⟩
    refine ⟨hf.add hg,fun γ hγ z => ?_,fun z hz => ?_⟩
    · rw [Pi.add_apply,if' γ hγ,ig γ hγ,Pi.add_apply]
    · rw [Pi.add_apply,zf z hz,zg z hz,add_zero]
  smul_mem' := by
    rintro c f ⟨hf,if',zf⟩
    refine ⟨hf.smul c,fun γ hγ z => ?_,fun z hz => ?_⟩
    · rw [Pi.smul_apply,if' γ hγ,Pi.smul_apply]
    · rw [Pi.smul_apply,zf z hz,smul_zero]

theorem eigenspace_nonzero (v : eigenspace M μ) (hv : v ≠ 0) :
    oneForm M v.val μ := by
  obtain ⟨hr,hi,hz⟩ := v.property
  refine ⟨⟨hr.sm, ?_, hr.eig, hr.bd, hr.cusp⟩, hi⟩
  by_contra! h
  apply hv
  apply Subtype.ext
  funext z
  by_cases hp : z ∈ H
  · exact h ⟨z,hp⟩
  · exact hz z hp

theorem eigenspace_all (f : Form) (hf : oneForm M f μ) :
    ∃ v : eigenspace M μ, ∀ z : ℍ, v.val z = f z := by
  obtain ⟨⟨hs,_,he,⟨C,hC⟩,hc⟩,hi⟩ := hf
  let u := H.indicator f
  have eq (z : ℍ) : u z = f z := Set.indicator_of_mem (show (z:ℂ) ∈ H from z.im_pos) f
  have sm : smooth u := hs.congr (fun z hz => eq ⟨z,hz⟩)
  have eig : eigen u μ := by
    intro z
    have h : u =ᶠ[𝓝 (z:ℂ)] f := by
      filter_upwards [openH.mem_nhds (show (z:ℂ) ∈ H from z.im_pos)] with x hx
      exact eq ⟨x,hx⟩
    rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds, eq z, he z]
  have bd : ∃ C : ℝ, ∀ z : ℍ, ‖u z‖ ≤ C :=
    ⟨C,fun z => by rw [eq z]; exact hC z⟩
  have cusp : vanish M u := by
    intro g y hy
    have hx : slice u g hy = slice f g hy := funext fun x => eq _
    rw [hx,hc g y hy]
  refine ⟨⟨u,⟨⟨sm,eig,bd,cusp⟩,?_,?_⟩⟩,eq⟩
  · intro g hg z
    rw [eq,eq,hi g hg]
  · intro z hz
    exact Set.indicator_of_notMem hz f

def canonical (M : ℕ) (μ : ℝ) [FiniteDimensional ℂ (eigenspace M μ)] : Base M μ where
  V := eigenspace M μ
  form := (eigenspace M μ).subtype
  cusp := eigenspace_nonzero
  complete := eigenspace_all

end Fill.Lift.Slash
