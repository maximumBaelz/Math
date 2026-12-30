import ESArithmeticReduction
import ESBrauer
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Matrix IsDedekindDomain
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.ArithmeticGeometry.Place
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData LocalFieldModel)
open LocalCorrespondence.LF (deg)
open WeilDeligneTheory (ptV WeilDeligneRep₂ LocalInertiaGroup WW)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open scoped Classical
open scoped TensorProduct
open Module
namespace NumberFieldES
open Upstream Conductor
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {ψ : Fam k 2}

variable {d : ℕ} {I : Ideal (𝓞 k)} {D : Type} [DivisionRing D] [Algebra P.E D]

open TateAction


/-- The split factors of E tensor K give splitting over an arbitrary
E-field receiving K. This applies to p-adic fields of infinite E-degree. -/
theorem splits_after_map [NumberField P.E] (h : Splits P D d)
    (L : Type) [Field L] [CharZero L] [Algebra P.E L] (f : k →+* L) :
    Nonempty ((L ⊗[P.E] D) ≃ₐ[L] Matrix (Fin d) (Fin d) L) := by
  let q : (P.E ⊗[ℚ] k) →ₐ[P.E] L :=
    Algebra.TensorProduct.lift (Algebra.ofId P.E L) f.toRatAlgHom (fun _ _ => mul_comm _ _)
  let : FiniteDimensional P.E q.range :=
    Module.Finite.of_surjective q.rangeRestrict.toLinearMap q.rangeRestrict_surjective
  let J : IntermediateField P.E L := Algebra.IsAlgebraic.toIntermediateField q.range
  let u : (P.E ⊗[ℚ] k) →ₐ[P.E] J := q.rangeRestrict
  obtain ⟨e⟩ := h J u q.rangeRestrict_surjective
  refine ⟨(Brauer.extend_twice P.E J L D).symm.trans ?_⟩
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e).trans <|
    (Brauer.matrix_extension J L J d).trans <|
    (Algebra.TensorProduct.rid J L L).mapMatrix (m := Fin d)

/-- Any degree-one place of the base at p rules out ramification of D
above p, regardless of which place of its centre was chosen. -/
theorem no_ramification_of_map [NumberField P.E] (h : Splits P D 2)
    {p : ℕ} [Fact p.Prime] (j : k →+* ℚ_[p]) : ¬ RamifiedAt P D p := by
  rintro ⟨L, fl, cz, al, bl, fd, ns⟩
  exact ns (splits_after_map h L ((algebraMap ℚ_[p] L).comp j))

variable [CharZero D]

/-- The only possible obstruction at a prime not excluded by the
local tests occurs over a rational prime with no base-field map to Qp. -/
theorem residual_without_degree_one (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M) (hw : Trivial π) :
    ∃ (p : ℕ) (_ : Fact p.Prime), IsEmpty (k →+* ℚ_[p]) ∧
      ∀ v : Place k, ResidualPlace π P D I v → (p : 𝓞 k) ∈ v.asIdeal := by
  let _ : NumberField P.E := h.matched.2.2.1
  obtain ⟨p,fp,ns⟩ := ramification_of_trivial law st hp h M ha hw
  exact ⟨p,fp,⟨fun j => no_ramification_of_map ha.2.2.1 j ns⟩,fun _ rem => rem.2.1 p ns⟩

/-- Only finitely many primes have to be tested for the square conductor.
The test does not refer to a model, an inertia representation or D. -/
theorem square_of_small_maps (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M) (hw : Trivial π)
    (test : ∀ (p : ℕ) [Fact p.Prime], p - 1 ∣ 2 * finrank ℚ P.E →
      Nonempty (k →+* ℚ_[p])) : IsSquare I := by
  obtain ⟨p,fp,avoid,atp⟩ := residual_without_degree_one law st hp h M ha hw
  obtain ⟨_,_,odd⟩ := odd_exponents law st hp h M ha hw
  apply (square_iff_even h.exactIdeal.1).mpr
  intro v
  by_contra hv
  have rem := (odd v hv).2.2
  have bad := (h.exactIdeal.bad_iff_dvd h.matched.1 v).mpr rem.1
  have nd : ¬ p - 1 ∣ 2 * finrank ℚ P.E := fun hd => (test p hd).elim avoid.false
  have he := (bad_without_comparison law st hp h M ha hw rfl v bad).2 p fp.out (atp v rem) nd
  exact hv (by rw [he]; exact ⟨1,rfl⟩)

/-- When the coefficient field is rational, maps at just 2 and 3 suffice. -/
theorem rational_square_of_maps (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P 2 I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P 2 D M) (hw : Trivial π)
    (he : finrank ℚ P.E = 1) (j₂ : k →+* ℚ_[2]) (j₃ : k →+* ℚ_[3]) : IsSquare I := by
  apply square_of_small_maps law st hp h M ha hw
  intro p fp hd
  rw [he] at hd
  have eq : p = 2 ∨ p = 3 := by
    have := Nat.le_of_dvd (by decide : 0 < 2 * 1) hd
    have := fp.out.two_le
    omega
  rcases eq with rfl | rfl
  · exact ⟨j₂⟩
  · exact ⟨j₃⟩

/-- The full local conclusion for rational coefficients when each
conductor prime is either over a degree-one base place (possibly a different
place) or of norm p squared, with p at least five. -/
theorem rational_local_of_maps [NumberField P.E]
    (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P d D M)
    (he : finrank ℚ P.E = 1)
    (test : ∀ (p : ℕ) [Fact p.Prime] (v : Place k), v.asIdeal ∣ I →
      (p : 𝓞 k) ∈ v.asIdeal →
      Nonempty (k →+* ℚ_[p]) ∨ (5 ≤ p ∧ Ideal.absNorm v.asIdeal = p ^ 2)) :
    Consequences π P d I := by
  apply residual_comparison law st hp h M ha
  intro hw h2 v rem
  subst d
  obtain ⟨p,fp,avoid,atp⟩ := residual_without_degree_one law st hp h M ha hw
  have pv := atp v rem
  rcases test p v rem.1 pv with j | ⟨five,hq⟩
  · exact (j.elim avoid.false).elim
  · exact (rem.2.2.2.1 (Numerical.square_prime he fp.out five pv hq)).elim

/-- A criterion on the base alone gives the index-one conclusion
for every matched form of rational coefficient field and nonsquare conductor. -/
theorem rational_index_one_of_maps (law : Hasse.CyclicNormLaw) (st : Definite.RosatiStatement)
    (hp : ParallelTwo π) (h : ArithmeticData π P d I)
    (M : Lie.RationalModel P D) (ha : AlgebraData P d D M) (hw : Trivial π)
    (he : finrank ℚ P.E = 1) (j₂ : k →+* ℚ_[2]) (j₃ : k →+* ℚ_[3])
    (hn : ¬ IsSquare I) : d = 1 := by
  obtain ⟨_,_,_,_,_,_,cases,_⟩ := h.matched
  apply cases.resolve_right
  rintro rfl
  exact hn (rational_square_of_maps law st hp h M ha hw he j₂ j₃)

end NumberFieldES
#print axioms NumberFieldES.rational_index_one_of_maps
#print axioms NumberFieldES.splits_after_map
#print axioms NumberFieldES.no_ramification_of_map
#print axioms NumberFieldES.residual_without_degree_one
#print axioms NumberFieldES.square_of_small_maps
#print axioms NumberFieldES.rational_square_of_maps
#print axioms NumberFieldES.rational_local_of_maps
