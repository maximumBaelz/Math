import ESInertiaExtension
import ESInertiaCyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open NumberField MulAction Matrix
open scoped Pointwise
namespace NumberFieldES.GoodReduction
variable {K : Type} [Field K] [NumberField K] {v : Place K} {P : PrimeAbove v}

/-- Closedness is only used for the inertia kernel. No topology
on the target of the auxiliary representation is required. -/
theorem extension_on_block {Γ G : Type} [Group Γ] [Group G] (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ P.val)
    (T : Inertia P →* Γ) (ho : IsOpen (T.ker : Set (Inertia P)))
    (ρ : AbsGal K →* G) (hk : ∀ g : Inertia P, T g = 1 ↔ ρ g.val = 1)
    (hc : ∀ g s : Inertia P, Commute (ρ g.val) (ρ s.val))
    (hf : ∀ g : Inertia P, Commute (ρ J.val) (ρ g.val)) : ExtendsInertia P T := by
  have hi : CompactSpace (Inertia P) := (compact_pair P).2
  let i := inertiaInclusion P
  have he : Topology.IsClosedEmbedding i := inertia_embedding P
  let C := i '' (T.ker : Set (Inertia P))
  have cc : IsClosed C :=
    ((Subgroup.isClosed_of_isOpen _ ho).isCompact.image he.continuous).isClosed
  apply inertia_extension J hJ T ho
  intro a x y hy
  obtain ⟨h,hh,b,hb⟩ := decompose J hJ a
  let f (z : Decomp P) := (i b * z) * i x * (i b * z)⁻¹ * (i x)⁻¹
  have ct : Continuous (fun z : Decomp P => i b * z) := continuous_const.mul continuous_id
  have cl : IsClosed (f ⁻¹' C) := cc.preimage (((ct.mul continuous_const).mul ct.inv).mul continuous_const)
  have inc : (Set.range fun m : ℕ => J^m) ⊆ f ⁻¹' C := by
    rintro _ ⟨m,rfl⟩
    let d : Decomp P := i b * J^m
    obtain ⟨w,hw⟩ := (inertia_normal P).conj_mem (i x) ⟨x,rfl⟩ d
    change i w = d * i x * d⁻¹ at hw
    have ew : w.val = d.val * x.val * d.val⁻¹ := congrArg (fun g : Decomp P => g.val) hw
    have hcomm : Commute (ρ d.val) (ρ x.val) := by
      change Commute (ρ (b.val * J.val ^ m)) _
      rw [map_mul,map_pow]
      exact (hc b x).mul_left ((hf x).pow_left m)
    refine ⟨w*x⁻¹, (hk _).mpr ?_, ?_⟩
    · change ρ (w.val * x.val⁻¹) = 1
      rw [ew,map_mul,map_mul,map_mul,map_inv,map_inv,hcomm.eq]
      rw [mul_inv_cancel_right,mul_inv_cancel]
    · rw [map_mul,map_inv,hw]
  have hc' : f h ∈ C := closure_minimal inc cl hh
  have eq : i b * h = a := by rw [show i b = a*h⁻¹ from hb, inv_mul_cancel_right]
  obtain ⟨u,hu,eu⟩ := hc'
  unfold f at eu
  rw [eq,← show i y = a * i x * a⁻¹ from hy, ← map_inv, ← map_mul] at eu
  have eu' : u = y*x⁻¹ := he.injective eu
  subst u
  change T (y*x⁻¹) = 1 at hu
  rw [map_mul,map_inv] at hu
  exact mul_inv_eq_one.mp hu

theorem quotient_on_block {Γ F : Type} [Group Γ] [Finite Γ] [Field F] [IsAlgClosed F] [CharZero F]
    (J : Decomp P)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure K), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ P.val)
    (T : Inertia P →* Γ) (ho : IsOpen (T.ker : Set (Inertia P))) (onto : Function.Surjective T)
    (ρ : AbsGal K →* GL (Fin 2) F) (hk : ∀ g : Inertia P, T g = 1 ↔ ρ g.val = 1)
    (hd : ∀ g : Inertia P, (ρ g.val).val.det = 1)
    (hc : ∀ g s : Inertia P, Commute (ρ g.val) (ρ s.val))
    (hf : ∀ g : Inertia P, Commute (ρ J.val) (ρ g.val)) :
    IsCyclic Γ ∧ ExtendsInertia P T :=
  ⟨cyclic_on_block T onto (ρ.comp (Inertia P).subtype) hk hd hc,
    extension_on_block J hJ T ho ρ hk hc hf⟩
end NumberFieldES.GoodReduction
#print axioms NumberFieldES.GoodReduction.quotient_on_block
