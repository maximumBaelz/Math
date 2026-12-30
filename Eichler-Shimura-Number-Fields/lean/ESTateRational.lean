import ESTatePrincipal
import Obstruction01

/-!
# Rationality of the actual inertia traces

Traces descend through automorphisms of the motivic coefficient field.
Trace invariance under conjugacy then transports them to any Tate constituent.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData Rec)
open scoped Classical Pointwise
namespace NumberFieldES.Upstream
open GoodReduction Conductor
open WeilDeligneTheory (ptV)
open AbelianMotives.ClassicalResults₂.WeightOneSystems (IsRec)
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : GoodReduction.Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}
    {ℓ d : ℕ} [Fact ℓ.Prime]


variable [NumberField P.E]
theorem rational_inertia_trace (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    (hE : Module.finrank ℚ P.E = 1)
    {U : WeilDeligneTheory.WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (hU : IsRec (motivic π) v U) (z : (ptV k v).W) (hz : z.val ∈ J (ptV k v)) :
    ∃ q : ℚ, (U.ρ z).trace = algebraMap ℚ ℂ q := by
  have hd := (Ramification.parameter_determinants hp hω hP hU).1
  obtain ⟨_,loc,_⟩ := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k
  let f := matInertia (x := ptV k v) U
  have : Finite f.range := matInertia_finite (x := ptV k v) U
  let ρ : f.range →* Matrix (Fin 2) (Fin 2) ℂ := (Units.coeHom _).comp f.range.subtype
  have hin : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  have hdet (y : f.range) : (ρ y).det = 1 := by
    obtain ⟨w, rfl⟩ := f.rangeRestrict_surjective y
    exact hd _ w.property
  let y := f.rangeRestrict ⟨z.val,hz⟩
  obtain ⟨ζ,hζ,hτ⟩ := Block.primitive_trace ρ hin hdet y
  have hpos := orderOf_pos y
  have hi : IsIntegral P.E (ρ y).trace := by
    rw [hτ]
    exact ((hζ.isIntegral hpos).add (hζ.inv.isIntegral hpos)).tower_top
  have hfix : ∀ σ : ℂ ≃+* ℂ, (∀ a : P.E, σ (a : ℂ) = (a : ℂ)) →
      σ (ρ y).trace = (ρ y).trace :=
    self_conjugate_trace Results.words.1.2.2.2.1.classes hP (((loc P π hP).1 v).2) hp.1 U hU z
  obtain ⟨x,hx⟩ := descent_trace P.E (ρ y).trace hi hfix
  obtain ⟨q,rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hE).2 x
  exact ⟨q,hx.symm.trans (IsScalarTower.algebraMap_apply ℚ P.E ℂ q).symm⟩

theorem Linked.rational_tate_trace (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π) (hi : P.Index d)
    (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v)) (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (Q : PrimeAbove v) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t)
    (hE : Module.finrank ℚ P.E = 1) (g : Inertia Q) :
    ∃ q : ℚ, (t g.val).val.trace = algebraMap ℚ (PadicAlgCl ℓ) q := by
  obtain ⟨c,e⟩ := prime_chart Q
  obtain ⟨U,hU,_⟩ := Ramification.matched_parameter (v := v) hp hω hP
  obtain ⟨V,i,⟨X,_,iso⟩,_,act⟩ := h.constituent_abel ll hP hi hn hc away lam t ht c U hU
  have hI := prime_chart_inertia e g.val (Ideal.mem_inertia.mp g.property)
  obtain ⟨w,hw,ew⟩ := act g.val (.inl hI)
  have hwI : w.val ∈ J (ptV k v) := by
    rw [hw]
    exact (J (ptV k v)).inv_mem hI
  obtain ⟨q,hq⟩ := rational_inertia_trace hp hω hP hE hU w hwI
  have hh := iso w
  change X.val * V.ρ w = i.mapMatrix (U.ρ w) * X.val at hh
  refine ⟨q, ?_⟩
  calc
    (t g.val).val.trace = (V.ρ w).trace := by rw [← ew,trace_transpose]
    _ = (i.mapMatrix (U.ρ w)).trace := by
      rw [← trace_units_conj X (V.ρ w),hh,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
    _ = i (U.ρ w).trace := (AddMonoidHom.map_trace i (U.ρ w)).symm
    _ = _ := by rw [hq]; simp

/-- For a rational centre the faithful inertia representation has rational traces. -/
theorem Linked.principal_tate_rational (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π) (hi : P.Index d)
    (hdim : topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ))
    (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v)) (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (Q : PrimeAbove v) (T : Tate ℓ P.A) (J : Decomp Q)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure k), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ Q.val)
    (hE : Module.finrank ℚ P.E = 1) :
    ∃ t : Rep k ℓ 2, (∀ g : Inertia Q, T.ρ g.val = 1 ↔ t g.val = 1) ∧
      (∀ g : Inertia Q, (t g.val).val.det = 1) ∧
      (∀ g s : Inertia Q, Commute (t g.val) (t s.val)) ∧
      (∀ g : Inertia Q, Commute (t J.val) (t g.val)) ∧
      ∀ g : Inertia Q, ∃ q : ℚ, (t g.val).val.trace = algebraMap ℚ (PadicAlgCl ℓ) q := by
  obtain ⟨⟨lam⟩,parts⟩ := index_parts (ℓ := ℓ) hp hP hi
  obtain ⟨t,ht⟩ := parts lam
  have hf (g : Inertia Q) := h.comm_tate ll hp hω hP hi hn hc away lam t ht Q J.val g.val hJ
    (Ideal.mem_inertia.mp g.property)
  refine ⟨t,h.inertia_component ll hp hω hP hi hdim hn hc away Q T lam t ht,
    fun g => (hf g).2,?_,fun g => (hf g).1,
    h.rational_tate_trace ll hp hω hP hi hn hc away Q lam t ht hE⟩
  intro g s
  exact (h.comm_tate_inertia ll hp hω hP hi hn hc away lam t ht Q g.val s.val
    (Ideal.mem_inertia.mp g.property) (Ideal.mem_inertia.mp s.property)).1

end NumberFieldES.Upstream
#print axioms NumberFieldES.Upstream.Linked.principal_tate_rational
