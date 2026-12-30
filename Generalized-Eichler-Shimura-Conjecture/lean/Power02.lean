import ESGlobalA
import ESTaylor

/-! Splitting and degree bounds for the actual algebra obtained by the matching. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
open NumberField Module
open MainClauses.AbelianCuspForms
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open scoped Classical TensorProduct
namespace NumberFieldES.Taylor
variable {k : Fld} [NumberField k] {π : CF k} {P : Pair k ℂ} [NumberField P.E]
  {d : ℕ} {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

theorem index_one_field (M : Lie.RationalModel P D) (idx : P.Index 1) :
    Nonempty (P.E ≃ₐ[P.E] D) := by
  have hr : finrank P.E D = 1 := by simpa using M.relative_rank idx
  let f := Algebra.ofId P.E D
  refine ⟨AlgEquiv.ofBijective f ⟨f.injective,?_⟩⟩
  intro x
  obtain ⟨c,h⟩ := (finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).mp hr x
  exact ⟨c,by change algebraMap P.E D c = x; simpa [Algebra.smul_def] using h⟩

private theorem some_quotient (E A : Type) [Field E] [CommRing A] [Algebra E A] [Nontrivial A] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra E F) (q : A →ₐ[E] F), Function.Surjective q := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  exact ⟨_,inferInstance,inferInstance,Ideal.Quotient.mkₐ E m, Ideal.Quotient.mkₐ_surjective E m⟩

theorem some_splitting (h : Splits P D d) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra P.E F),
      Nonempty ((F ⊗[P.E] D) ≃ₐ[F] Matrix (Fin d) (Fin d) F) := by
  obtain ⟨F,fld,alg,q,hq⟩ := some_quotient P.E (P.E ⊗[ℚ] k)
  exact ⟨F,fld,alg,h F q hq⟩

/-- The power B^(2/d) has an endomorphism algebra of degree two over E,
    split over every finite compositum. Test every embedded number field,
    without assuming that its image contains the centre. -/
structure PowerData (P : Pair k ℂ) (D : Type) [DivisionRing D] [Algebra P.E D] (d : ℕ) : Prop where
  size : 2 / d * d = 2
  rank : finrank P.E (Matrix (Fin (2/d)) (Fin (2/d)) D) = 4
  splits : ∀ (F : Type) [Field F] [Algebra P.E F] [FiniteDimensional P.E F] (_ : k →+* F),
    Nonempty ((F ⊗[P.E] Matrix (Fin (2/d)) (Fin (2/d)) D) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)
  simple : ∀ (L : Type) [Field L] [NumberField L] (_ : L →+* D),
    finrank ℚ L ≤ d * finrank ℚ P.E ∧ finrank ℚ L < 2 * (d * finrank ℚ P.E)
  power : ∀ (L : Type) [Field L] [NumberField L] (_ : L →+* Matrix (Fin (2/d)) (Fin (2/d)) D),
    finrank ℚ L ≤ 2 * finrank ℚ P.E ∧ finrank ℚ L < 2 * (2 * finrank ℚ P.E)
  real : ∀ τ : k →+* ℂ, ComplexEmbedding.IsReal τ → d = 1 ∧ Nonempty (P.E ≃ₐ[P.E] D)

omit [NumberField P.E] in
theorem powers (h : MatchedData π P d) (M : Lie.RationalModel P D) :
    PowerData P D d := by
  obtain ⟨_,_,hNF,_,idx,_,cases,real,_,lie,_⟩ := h
  have pos : 0 < d := by omega
  have size : 2 / d * d = 2 := by rcases cases with rfl | rfl <;> decide
  have rank := M.relative_rank idx
  let : FiniteDimensional P.E D := .of_finrank_pos (by rw [rank]; positivity)
  have hs : Splits P D d := fun F _ _ q hq => Lie.split_factor M F q hq pos idx lie
  obtain ⟨F,fld,alg,⟨s⟩⟩ := some_splitting hs
  refine ⟨size,?_,?_,?_,fun L _ _ f => ESTaylor.taylorNonCM size s f,?_⟩
  · rw [Module.finrank_matrix, rank, Fintype.card_fin]
    rcases cases with rfl | rfl <;> decide
  · intro L _ _ _ j
    obtain ⟨sp⟩ := Lie.split_field M L j pos idx lie
    let e : (Unit × Fin (2 / d)) × Fin d ≃ Fin 2 :=
      Fintype.equivOfCardEq (by simp [size])
    exact ⟨(ESTaylor.amplify (I := Fin (2 / d)) sp).trans (Matrix.reindexAlgEquiv L L e)⟩
  · intro L _ _ f
    have le := ESTaylor.simpleFieldDegree s f
    have hp : 0 < d * finrank ℚ P.E := Nat.mul_pos pos Module.finrank_pos
    exact ⟨le, by omega⟩
  · intro τ hτ
    have t := real τ hτ
    exact ⟨t, index_one_field M (t ▸ idx)⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.some_splitting
#print axioms NumberFieldES.Taylor.powers
