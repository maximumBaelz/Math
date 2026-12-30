import ESPeriodFlatE
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open PadicHodge TensorProduct Matrix Module
open MainClauses.ArithmeticGeometry.Ring
open scoped Classical
namespace NumberFieldES.Period

theorem finrank_iSup {Ω V ι : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [Fintype ι] (U : ι → Submodule Ω V) [∀ i, FiniteDimensional Ω (U i)] (hi : iSupIndep U) :
    finrank Ω (⨆ i, U i : Submodule Ω V) = ∑ i, finrank Ω (U i) := by
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj hi.dfinsupp_lsum_injective]
  exact Module.finrank_directSum Ω (fun i => ↥(U i))

theorem cover {F K Ω V : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [IsAlgClosed Ω] [FiniteDimensional F K] [Algebra.IsSeparable F K]
    [AddCommGroup V] [Module Ω V] (U : (K →ₐ[F] Ω) → Submodule Ω V)
    (D H : Submodule Ω V) (hfin : FiniteDimensional Ω D)
    (le : ∀ s, U s ≤ D) (dim : ∀ s, finrank Ω (U s) = 2)
    (eig : ∀ a : K, ∃ T : Module.End Ω V, ∀ s, U s ≤ T.eigenspace (s a))
    (hD : finrank Ω D ≤ 2 * finrank F K) (hH : ∀ s, U s ≤ H) : D ≤ H := by
  let B := Field.powerBasisOfFiniteOfSeparable F K
  have he : Function.Injective (fun s : K →ₐ[F] Ω => s B.gen) :=
    fun _ _ h => B.algHom_ext h
  obtain ⟨T, hT⟩ := eig B.gen
  have hi : iSupIndep U := ((Module.End.eigenspaces_iSupIndep T).comp he).mono hT
  let : ∀ s, FiniteDimensional Ω (U s) := fun s => Submodule.finiteDimensional_of_le (le s)
  have eq : (⨆ s, U s) = D := by
    apply Submodule.eq_of_le_of_finrank_le (iSup_le le)
    rw [finrank_iSup U hi]
    simp only [dim, Finset.sum_const, Finset.card_univ, AlgHom.card, smul_eq_mul]
    rw [mul_comm (finrank F K)]
    exact hD
  exact (le_of_eq eq.symm).trans (iSup_le hH)

variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {ρ : Γ p → GL (Fin 2) (Qp p)}

theorem full_piece (τ : Γ p) (hfin : FiniteDimensional (Qp p) (FontaineDdR K ρ))
    (dim : finrank (Qp p) (deRhamEmbeddingPart K ρ τ) = 2)
    (hz : gradedPieceDim (deRhamEmbeddingPart K ρ τ) 0 = 1)
    (ho : gradedPieceDim (deRhamEmbeddingPart K ρ τ) 1 = 1) :
    deRhamEmbeddingPart K ρ τ ≤ DeRhamFiltrationTensor p (Qp p) 2 0 := by
  let M := deRhamEmbeddingPart K ρ τ
  let : FiniteDimensional (Qp p) M := Submodule.finiteDimensional_of_le
    (show M ≤ FontaineDdR K ρ from inf_le_left)
  let Q := M ⊓ DeRhamFiltrationTensor p (Qp p) 2 0
  have le : Q ≤ M := inf_le_left
  have eq : Q = M := by
    refine Submodule.eq_of_le_of_finrank_le le ?_
    unfold gradedPieceDim at hz ho
    change finrank (Qp p) (deRhamEmbeddingPart K ρ τ) ≤
      finrank (Qp p) ↥(deRhamEmbeddingPart K ρ τ ⊓ DeRhamFiltrationTensor p (Qp p) 2 0)
    rw [show (0 : ℤ) + 1 = 1 by decide] at hz
    rw [dim]
    exact (show ∀ a b c : ℕ, a-b=1 → b-c=1 → 2 ≤ a by omega) _ _ _ hz ho
  exact inf_eq_left.mp eq

def extend (s : K →ₐ[ℚ_[p]] Qp p) : Γ p :=
  AlgEquiv.ofBijective (s.liftNormal (Qp p))
    (Algebra.IsAlgebraic.algHom_bijective₂ _ (AlgHom.id ℚ_[p] (Qp p))).1

lemma extend_apply (s : K →ₐ[ℚ_[p]] Qp p) (a : K) : extend s a = s a :=
  s.liftNormal_commutes (Qp p) a

private def scal (a : Qp p) : Module.End (Qp p) (Fin 2 → Qp p ⊗[ℤ_[p]] BdR p) :=
  (((1 : Qp p) ⊗ₜ[ℤ_[p]] W.fZ p a) • LinearMap.id)

theorem eigen (s : K →ₐ[ℚ_[p]] Qp p) (a : K) :
    deRhamEmbeddingPart K ρ (extend s) ≤ (scal a).eigenspace (s a) := by
  refine inf_le_of_right_le (Submodule.span_le.mpr ?_)
  intro d hd
  apply Module.End.mem_eigenspace_iff.mpr
  rw [← extend_apply s a]
  exact hd a a.property

theorem full_filtration (hr : IsRep K ρ) (adm : Admissibility K ρ) (fil : Filtration K ρ)
    (hw : ∀ τ, gradedPieceDim (deRhamEmbeddingPart K ρ τ) 0 = 1 ∧
        gradedPieceDim (deRhamEmbeddingPart K ρ τ) 1 = 1) :
    FontaineDdR K ρ ≤ DeRhamFiltrationTensor p (Qp p) 2 0 := by
  let : FiniteDimensional ℚ_[p] K := hr.finite
  let U (s : K →ₐ[ℚ_[p]] Qp p) := deRhamEmbeddingPart K ρ (extend s)
  have dim (s) : finrank (Qp p) (U s) = 2 := (fil.weights (extend s)).choose_spec.2.1
  exact cover U _ _ adm.finite.2.2 (fun _ => inf_le_left) dim
    (fun a => ⟨scal a,fun s => eigen s a⟩) adm.le.2
    (fun s => full_piece (extend s) adm.finite.2.2 (dim s) (hw _).1 (hw _).2)
end NumberFieldES.Period
#print axioms NumberFieldES.Period.full_filtration
