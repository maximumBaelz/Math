import ESTaylorCombined
/-!
# Lifting a simultaneous eigenclass through compactly supported forms

The least-norm representative of a functional is orthogonal to the common
kernel of the test integrals. The adjoint relations at good primes ensure
that this orthogonal complement is Hecke-stable. Thus an ordinary eigenclass
in the image of compact forms has an actual harmonic eigenvector, even if
the space of closed forms is infinite dimensional.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open NumberField Filter
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical InnerProductSpace
namespace NumberFieldES.Taylor
namespace ClosedForms
variable {Z D : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [AddCommGroup D] [Module ℂ D] {I : Type}

theorem evaluate_hecke (F : ClosedForms I Z D) (i : I) (z : Z) :
    F.evaluate (F.hecke i z) = (F.transpose i).dualMap (F.evaluate z) :=
  LinearMap.ext (fun d => F.change_vars i d z)

theorem evaluate_projection (F : ClosedForms I Z D) (z : Z) :
    F.evaluate ((LinearMap.ker F.evaluate)ᗮ.starProjection z) = F.evaluate z := by
  let K := LinearMap.ker F.evaluate
  have hz := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) z
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hz
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.ext
  intro d
  have hs : (↑K : Set Z) ⊆ (↑(LinearMap.ker (F.integral d).toLinearMap) : Set Z) := by
    intro u hu
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hu : F.evaluate u = 0) d
  exact closure_minimal hs (F.integral d).isClosed_ker hz

theorem simultaneous_lift (F : ClosedForms I Z D)
    (hadj : ∀ i, ∀ z, F.evaluate z = 0 →
      F.evaluate (ContinuousLinearMap.adjoint (F.hecke i) z) = 0)
    {θ : I → ℂ} {x : Module.Dual ℂ D}
    (he : ∀ i, (F.transpose i).dualMap x = θ i • x)
    {z : Z} (hz : F.evaluate z = x) :
    ∃ y ∈ F.cobᗮ, F.evaluate y = x ∧ ∀ i, F.hecke i y = θ i • y := by
  let K := LinearMap.ker F.evaluate
  let y := Kᗮ.starProjection z
  have hy : y ∈ Kᗮ := Submodule.starProjection_apply_mem _ _
  have hyx : F.evaluate y = x := (F.evaluate_projection z).trans hz
  have hK : F.cob ≤ K := by
    intro a ha
    exact LinearMap.ext (fun d => F.stokes d a ha)
  refine ⟨y,Submodule.orthogonal_le hK hy,hyx,?_⟩
  intro i
  have ht : F.hecke i y ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro a ha
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hy _ (hadj i a ha)
  have hd : F.hecke i y - θ i • y ∈ K ⊓ Kᗮ := by
    refine ⟨LinearMap.mem_ker.mpr ?_,Kᗮ.sub_mem ht (Kᗮ.smul_mem _ hy)⟩
    rw [map_sub,map_smul,evaluate_hecke,hyx,he,sub_self]
  rw [Submodule.inf_orthogonal_eq_bot] at hd
  exact sub_eq_zero.mp hd

variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)}
/-- Adjoint identities of the two spherical correspondences. The transpose
of the central translation on compact tests is onto. -/
structure StarRelations (F : ClosedForms (Operators N) Z D) : Prop where
  onto : ∀ v : Good N, Function.Surjective (F.transpose (.inr v))
  central : ∀ (v : Good N) z,
    F.hecke (.inr v) (ContinuousLinearMap.adjoint (F.hecke (.inr v)) z) = z
  prime : ∀ (v : Good N) z,
    F.hecke (.inr v) (ContinuousLinearMap.adjoint (F.hecke (.inl v)) z) = F.hecke (.inl v) z

omit [NumberField ↥k] in
theorem StarRelations.adjoint {F : ClosedForms (Operators N) Z D}
    (s : StarRelations F) (i : Operators N) (z : Z) (hz : F.evaluate z = 0) :
    F.evaluate (ContinuousLinearMap.adjoint (F.hecke i) z) = 0 := by
  have cancel (v : Good N) (u : Z) (h : F.evaluate (F.hecke (.inr v) u) = 0) :
      F.evaluate u = 0 := by
    rw [F.evaluate_hecke] at h
    ext d
    obtain ⟨d,rfl⟩ := s.onto v d
    exact LinearMap.congr_fun h d
  rcases i with v | v
  · apply cancel v
    rw [s.prime,F.evaluate_hecke,hz,map_zero]
  · apply cancel v
    rw [s.central,hz]

theorem harmonic_eigenvector {B : Type} {p : Good N} {w : 𝓞 k}
    {W : B → Type} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
    (F : ClosedForms (Operators N) Z D) (s : StarRelations F)
    (G : Restriction F.comparison W p w) (hw : RayGenerator p w)
    {θ : Operators N → ℂ} {x : Module.Dual ℂ D} (hx : x ≠ 0)
    (he : ∀ i, (F.transpose i).dualMap x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ y ∈ F.cobᗮ, y ≠ 0 ∧ F.evaluate y = x ∧ ∀ i, F.hecke i y = θ i • y := by
  obtain ⟨c,hc⟩ := G.compact_lift hw (x := x) (he (.inl p)) hn
  obtain ⟨y,hy,hyx,hθ⟩ := F.simultaneous_lift s.adjoint he (z := c.val) hc
  exact ⟨y,hy,fun h => hx (by rw [← hyx,h,map_zero]),hyx,hθ⟩
end ClosedForms
end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.ClosedForms.harmonic_eigenvector

