import ESTateConstituents
import ESPrincipalTate

/-!
# Faithfulness of a single constituent on the full inertia image

The local comparison gives a common inertia kernel across the embeddings.
The decomposition of the full module then identifies the common kernel
with the actual Tate kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
noncomputable section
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
open GoodReduction
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : GoodReduction.Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}
    {ℓ d : ℕ} [Fact ℓ.Prime]

theorem index_parts (hp : ParallelTwo π) (hP : Belongs P π) (hi : P.Index d) :
    Nonempty (P.E →+* PadicAlgCl ℓ) ∧ ∀ lam : P.E →+* PadicAlgCl ℓ,
      ∃ t : Rep k ℓ 2, Constituent P.A (fun e => lam (P.toImageField e)) d t := by
  have H := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex,loc,_⟩ := H.2.2.2.1 k
  obtain ⟨c⟩ := ex.closure
  obtain ⟨ne,parts⟩ := ex.part P d ℓ hi
  refine ⟨ne,fun lam => ?_⟩
  obtain ⟨n,t,ht⟩ := (parts lam).2
  have he := ((loc P π hP).2 ℓ lam c n d t ht).1.trans hp.1
  subst n
  exact ⟨t,ht⟩

theorem Linked.match_dimension (h : Linked ε r P π ψ) (hp : ParallelTwo π)
    (hP : Belongs P π) (hi : P.Index d) :
    topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ) := by
  have H := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨w,hwπ,_⟩ := h.system
  obtain ⟨hr,_,hm⟩ := (H.2.2.1 k).2.2 w π hwπ
  obtain ⟨_,g,hg,he⟩ := (H.1.2 k).dimension P w d ((hm P).mpr hP) hi
  rw [show w.f.n = 2 from hr.symm.trans hp.1,Nat.mul_assoc] at he
  rw [hg,show g = d * Module.finrank ℚ P.E by omega]

variable [NumberField P.E]

theorem Linked.inertia_component (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π) (hi : P.Index d)
    (hdim : topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ))
    (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v)) (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (Q : PrimeAbove v) (T : Tate ℓ P.A) (lam : P.E →+* PadicAlgCl ℓ) (t : Rep k ℓ 2)
    (ht : Constituent P.A (fun e => lam (P.toImageField e)) d t) (g : Inertia Q) :
    T.ρ g.val = 1 ↔ t g.val = 1 := by
  constructor
  · intro hT
    simpa only [map_one] using constituent_follows T ht g.val 1 (by rw [map_one,hT])
  · intro hT
    rw [← map_one T.ρ]
    apply tate_separates hdim
    intro lam'
    obtain ⟨t',ht'⟩ := (index_parts (ℓ := ℓ) hp hP hi).2 lam'
    refine ⟨t',ht',?_⟩
    rw [map_one]
    exact (h.same_inertia_kernel ll hp hω hP hi hn hc away lam t ht lam' t' ht' Q g.val
      (Ideal.mem_inertia.mp g.property)).mp hT

/-- One two-dimensional representation detects exactly the full inertia
kernel, for every choice of full Tate realization. -/
theorem Linked.principal_tate_image (h : Linked ε r P π ψ) (ll : IsLocalLanglandsData a ε r)
    (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π) (hi : P.Index d)
    (hdim : topologicalKrullDim P.A.X.left = (d * Module.finrank ℚ P.E : ℕ))
    (hn : (ψ.fin v).N = 0) (hc : CommWeil (ψ.fin v)) (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (Q : PrimeAbove v) (T : Tate ℓ P.A) (J : Decomp Q)
    (hJ : ∀ x : 𝓞 (AlgebraicClosure k), J.val • x - x ^ Ideal.absNorm v.asIdeal ∈ Q.val) :
    ∃ t : Rep k ℓ 2, (∀ g : Inertia Q, T.ρ g.val = 1 ↔ t g.val = 1) ∧
      (∀ g : Inertia Q, (t g.val).val.det = 1) ∧
      (∀ g s : Inertia Q, Commute (t g.val) (t s.val)) ∧
      ∀ g : Inertia Q, Commute (t J.val) (t g.val) := by
  obtain ⟨⟨lam⟩,parts⟩ := index_parts (ℓ := ℓ) hp hP hi
  obtain ⟨t,ht⟩ := parts lam
  have hf (g : Inertia Q) := h.comm_tate ll hp hω hP hi hn hc away lam t ht Q J.val g.val hJ
    (Ideal.mem_inertia.mp g.property)
  refine ⟨t,h.inertia_component ll hp hω hP hi hdim hn hc away Q T lam t ht,
    fun g => (hf g).2,?_,fun g => (hf g).1⟩
  intro g s
  exact (h.comm_tate_inertia ll hp hω hP hi hn hc away lam t ht Q g.val s.val
    (Ideal.mem_inertia.mp g.property) (Ideal.mem_inertia.mp s.property)).1

end NumberFieldES.Upstream
#print axioms NumberFieldES.Upstream.Linked.principal_tate_image
