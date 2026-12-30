import ESPowerTests
import ESDeter04
import ESFrobeniusGln

/-!
# Detecting a fixed root on each cyclic subgroup

The roots of X^N-u form a finite Galois set. Fixing at least one of them
is a closed conjugation-invariant condition. Chebotarev therefore extends
the local conclusion at almost every place to every Galois element.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField Polynomial Filter IsDedekindDomain
open ArtinSatoTate (FrobAt FrobeniusExistsAtEveryPlace)
open WeilDeligneTheory (principalIdele₄)
open NumberFieldES.GoodReduction (Place)
open scoped Classical Pointwise
namespace NumberFieldES.Wang

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

omit [NumberField K] in
theorem fixed_root_closed (u : Ω) {N : ℕ} (hN : 0 < N) :
    IsClosed {g : Gal(Ω/K) | ∃ z : Ω, z ^ N = u ∧ g z = z} := by
  have hfinite : Set.Finite {z : Ω | z ^ N = u} := by
    have he := finite_setOfPred_isRoot (monic_X_pow_sub_C u hN.ne').ne_zero
    simpa only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] using he
  have hc (z : Ω) : IsClosed (MulAction.stabilizer Gal(Ω/K) z : Set Gal(Ω/K)) :=
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) z)
  convert hfinite.isClosed_biUnion (f := fun z => (MulAction.stabilizer Gal(Ω/K) z : Set Gal(Ω/K)))
    (fun z _ => hc z) using 1
  ext g
  simp [MulAction.mem_stabilizer_iff]

omit [NumberField K] [IsGalois K Ω] in
theorem fixed_root_conj {u : Ω} {N : ℕ} (hu : ∀ τ : Gal(Ω/K), τ u = u)
    {g g' : Gal(Ω/K)} (hc : IsConj g g')
    (h : ∃ z : Ω, z ^ N = u ∧ g z = z) :
    ∃ z : Ω, z ^ N = u ∧ g' z = z := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨τ,rfl⟩ := isConj_iff.mp hc
  refine ⟨τ z, by rw [← map_pow, hz, hu], ?_⟩
  rw [AlgEquiv.mul_apply]
  change τ (g (τ.symm (τ z))) = τ z
  rw [τ.symm_apply_apply, he]

/-- A cofinite family of local fixed roots suffices. -/
theorem fixed_root_from_frob (cheb : ESDeter.FiniteChebotarev K)
    (u : Kˣ) {N : ℕ} (hn : 0 < N)
    (hf : ∀ᶠ v : Place K in cofinite, ∀ Φ : FrobAt (AlgebraicClosure K) v,
      ∃ z : AlgebraicClosure K, z ^ N = algebraMap K (AlgebraicClosure K) u.val ∧
        (Φ.σ : Gal(AlgebraicClosure K/K)) z = z)
    (g : Gal(AlgebraicClosure K/K)) :
    ∃ z : AlgebraicClosure K, z ^ N = algebraMap K (AlgebraicClosure K) u.val ∧ g z = z := by
  have dense := ESDeter.frobenius_dense cheb Frobenius.gln_frobenius hf
  refine closure_minimal ?_ (fixed_root_closed (K := K) _ hn) (dense g)
  rintro t ⟨v, hv, Φ, hc⟩
  exact fixed_root_conj (fun τ => τ.commutes u.val) hc (hv Φ)

theorem fixed_root_from_places (cheb : ESDeter.FiniteChebotarev K)
    {S : Finset (Place K)} (u : Kˣ) {N : ℕ} (hn : 0 < N)
    (hl : ∃ T : Finset (Place K), ∀ v ∉ T, (∃ b : (v.adicCompletion K)ˣ,
        b ^ N = eval v (principalIdele₄ K u)) →
        ∀ (P : Ideal (𝓞 (AlgebraicClosure K))) [P.IsPrime] [P.LiesOver v.asIdeal]
          (g : Gal(AlgebraicClosure K/K)), g ∈ MulAction.stabilizer Gal(AlgebraicClosure K/K) P →
            ∃ z : AlgebraicClosure K, z ^ N = algebraMap K (AlgebraicClosure K) u.val ∧ g z = z)
    (h : ∀ v ∉ S, ∃ b : (v.adicCompletion K)ˣ, b ^ N = eval v (principalIdele₄ K u))
    (g : Gal(AlgebraicClosure K/K)) :
    ∃ z : AlgebraicClosure K, z ^ N = algebraMap K (AlgebraicClosure K) u.val ∧ g z = z := by
  obtain ⟨T,hT⟩ := hl
  apply fixed_root_from_frob cheb u hn _ g
  have hS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have hT' : ∀ᶠ v in cofinite, v ∉ T := T.finite_toSet.compl_mem_cofinite
  filter_upwards [hS,hT'] with v hv hw Φ
  have := Φ.prime
  have := Φ.lies
  exact hT v hw (h v hv) Φ.P Φ.σ Φ.σ.property

end NumberFieldES.Wang
#print axioms NumberFieldES.Wang.fixed_root_closed
#print axioms NumberFieldES.Wang.fixed_root_conj
#print axioms NumberFieldES.Wang.fixed_root_from_frob
#print axioms NumberFieldES.Wang.fixed_root_from_places