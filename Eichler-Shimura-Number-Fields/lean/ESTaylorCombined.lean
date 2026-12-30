import ESTaylorGraded
import ESTaylorProjection

/-!
# Corollary 7 using the Hilbert-space and graded-boundary comparisons

The input eigenclass belongs to the dual of compact complementary
cohomology. The setup uses Poincaré duality in that description, the
geometric restriction and spectral inputs of ESTaylorGraded, and the
actions on closed forms of ESTaylorProjection. Identification of these
objects with the actual locally symmetric space is still required.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open NumberField Module Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open scoped Classical
namespace NumberFieldES.Taylor
variable {k : Fld} [NumberField k]
variable {J Z D B V R : Type} [Fintype J]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
  {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k} {π : J → CF k}
  {W : B → Type} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]

theorem corollary_seven_graded (hw : RayGenerator p w)
    (F : ClosedForms (Operators N) Z D)
    (G : Restriction F.comparison W p w)
    (S : Spectrum F.comparison J V R (fun j => eigenvalues N (π j))) (T : DeterminantPart S p w)
    (spec : ∀ j, (π j).rk = 2 ∧ AutomorphicRepresentationsGL.Cen (π j).f.1 0 ∧
      (π j).f.Wt (fun _ _ => 0) ∧ ∀ v : Place k, LocalVector (π j) v (multiplicity v.asIdeal N))
    {θ : Operators N → ℂ} {x : Module.Dual ℂ D} (hx : x ≠ 0) (he : ∀ i, (F.transpose i).dualMap x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ ∧
      ∃ (P : Pair k ℂ) (d : ℕ) (I : Ideal (𝓞 k)) (Q : Place k → ℤ[X]),
      ArithmeticData σ P d I ∧ P.E = heckeField θ ∧ I ∣ N ∧ IsEulerProduct P.A Q ∧
      (∀ v : Good N, (σ.f.loc v.val).Sph ∧
        TaylorFactor P σ d (Q v.val) v.val ∧ NormCount P d θ Q v) ∧
      ∃ (D' : Type) (_ : DivisionRing D') (_ : CharZero D') (_ : Algebra P.E D')
        (M : Lie.RationalModel P D'), AlgebraData P d D' M ∧ PowerData P D' d ∧
          ∀ Y : AbelianVariety k, Lie.Power P Y (2/d) →
            Nonempty (Lie.RationalEnd Y (Matrix (Fin (2/d)) (Fin (2/d)) D')) := by
  have dict : MainClauses.ArithmeticGeometry.Dict.OverField k := Results.words.2.2.2.2.2.2.2.2.1.2 k
  have ep := Results.weights_zero_one_iff_abelian_varieties.2.2.2.1
  obtain ⟨σ,hσ⟩ := cusp_from_filtration hw G S T spec hx he hn
  obtain ⟨P,d,I,h,D',dr,hz,alg,M,ha⟩ := arithmetic σ hσ.1
  obtain ⟨hE,J',Q,hI,hN,_,hQ,hev⟩ := hσ.arithmetic_data dict ep (level_ne_zero p) h.matched
  have e := h.uniqueIdeal J' hI
  subst J'
  exact ⟨σ,hσ,P,d,I,Q,h,hE,hN,hQ,hev,D',dr,hz,alg,M,ha,powers h.matched M,
    fun _ U => ⟨U.model M h.matched.2.2.2.2.2.1⟩⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.corollary_seven_graded

