import Weil05
import ESComparison
import LieOrderB

/-! Semistable reduction and the geometric hypotheses for applying the local lemma.
The classical inputs are exposed as arguments, not added as constants. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Module NumberField Matrix CategoryTheory
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (Rec lf EpsilonFactorFunction)
open ESFrobenius
open scoped Classical
noncomputable section
namespace NumberFieldES
open Block Upstream

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {D : Type}
    [DivisionRing D] [CharZero D] [Algebra P.E D]

/-- The Néron/semistable input. No potential good reduction is postulated.
The last implication is the zero toric rank criterion on the chosen model. -/
inductive SemistableStage (P : Pair k ℂ) (D : Type) [DivisionRing D] [CharZero D]
    (v : Place k) : Prop where
  | mk {L : Type} [Field L] [NumberField L] [Algebra k L]
      (B : AbelianVariety L) (pr : B.X.left ⟶ P.A.X.left) (w : Place L)
      (bc : IsBaseChange (algebraMap k L) P.A.X B.X pr) (above : w.asIdeal.LiesOver v.asIdeal)
      (X : Type) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X]
      [Module D X] [IsScalarTower ℚ D X]
      (bound : (finrank ℚ X : WithBot ℕ∞) ≤ topologicalKrullDim P.A.X.left)
      (zero : finrank ℚ X = 0 → GoodReductionAt B w)

omit [NumberField ↥k] in
/-- Lemma 2 in the language of the public correspondence. -/
theorem potentially_good [NumberField P.E] (M : Lie.RationalModel P D)
    (h : P.Index 2)
    (hd : topologicalKrullDim P.A.X.left = (2 * finrank ℚ P.E : ℕ))
    {v : Place k} (stage : SemistableStage P D v) : PotentiallyGoodAt P.A v := by
  obtain ⟨B,pr,w,bc,above,X,bound,zero⟩ := stage
  have hr : finrank ℚ D = 4 * finrank ℚ P.E := M.rank h
  have : FiniteDimensional ℚ D := .of_finrank_pos (by rw [hr]; exact Nat.mul_pos (by decide) finrank_pos)
  rw [hd] at bound
  have hx : finrank ℚ X ≤ 2 * finrank ℚ P.E := by exact_mod_cast bound
  exact ⟨_,_,_,_,B,pr,w,bc,above,zero (Linear.torus_zero hr hx)⟩

/-- Residue quotient, specialization and local invariants used on one Tate
constituent. The inertia action, tame quotient and matrices are tied to the
same group homomorphism. Commutativity, cyclicity of Γ, the Brauer comparison,
and any constraint on the Weil--Deligne parameter are not inputs. -/
inductive Specialization (E Ω D Λ : Type) [Field E] [NumberField E]
    [Field Ω] [CharZero Ω] [Ring D] [Algebra ℚ D] [Algebra E D]
    [Group Λ] (T : Λ →* GL (Fin 2) Ω) (q : ℕ) : Prop where
  | mk {S R Γ G : Type} [Ring S] [Algebra ℚ S] [Ring R] [Nontrivial R]
      [Algebra ℚ R] [Algebra E R] [Group Γ] [Finite Γ] [TopologicalSpace Γ]
      [DiscreteTopology Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [TotallyDisconnectedSpace G] [Algebra E Ω]
      {a b : ℚ} {ha : a ≠ 0} {hb : b ≠ 0} {p f : ℕ}
      (hp : p.Prime) (hf : 0 < f) (hq : p^f = q)
      (localData : ∀ n : ℕ, 2 < n → ∃ I : Brauer.LocalTheory (CyclotomicField n ℚ),
        I.HamiltonAt p (symbolCSA a b ha hb))
      (A : Fibre E Ω D S R Γ (symbolCSA a b ha hb) (p^f))
      (s : GroupExtension Γ G profiniteZ.{0}) (hπ : Continuous s.rightHom)
      (J : G) (hJ : s.rightHom J = arithmetic) (ρ : G →* Block.Mat Ω)
      (hρ : ∀ x, ρ (s.inl x) = A.r (A.X x)) (hj : ρ J = A.r A.j)
      (W : Subgroup Γ) [W.Normal] (hW : IsPGroup p W) [IsCyclic (Γ ⧸ W)]
      (htame : ∀ x, QuotientGroup.mk' W (s.conjAct J x) = (QuotientGroup.mk' W x) ^ (p^f))
      (res : Λ →* G) (factor : ∀ u, (T u).val = ρ (res u))

theorem Specialization.comm {E Ω D Λ : Type} [Field E] [NumberField E]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Ring D] [Algebra ℚ D] [Algebra E D]
    [FiniteDimensional ℚ D] [IsScalarTower ℚ E D] [Group Λ] {T : Λ →* GL (Fin 2) Ω}
    {q : ℕ} (h : Specialization E Ω D Λ T q) (x y : Λ) : T x * T y = T y * T x := by
  obtain ⟨hp, _, _, localData, A, s, hπ, J, hJ, ρ, hρ, hj, W, hW, htame, res, factor⟩ := h
  have hcomm := (A.local_structure hp (comparison_of_local_theory E Ω hp localData)
    s hπ J hJ ρ hρ hj W hW htame).2.2.1
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, factor, factor]
  exact (show Commute (res x) (res y) from isMulCommutative_iff.mp hcomm _ _).map ρ

end NumberFieldES
#print axioms NumberFieldES.potentially_good
#print axioms NumberFieldES.Specialization.comm
