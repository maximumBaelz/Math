import ESTaylorGerms
import ESTaylorGeometricA

/-!
The cochain extension, Hecke pullbacks, spectral realization and local
vector data are hypotheses. We combine them with the arithmetic
correspondence for the same eigensystem and a genuine abelian power.
The point formula in TraceCount is conditional on ExteriorTraces.
-/
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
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

variable {U Y Z₀ Y₀ : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup Y₀] [Module ℂ Y₀]

theorem from_cochains (hw : RayGenerator p w)
    (F : ClosedForms (Operators N) Z D)
    {res : Module.Dual ℂ D →ₗ[ℂ] (∀ b, W b)}
    (C : Germs F.comparison res U Y Z₀ Y₀)
    (E : ∀ b, Edge k (W b)) (e : B → 𝓞 k) (he' : ∀ b, e b ∉ p.val.asIdeal)
    (hpb : let _ : Fintype (Residue p) := Fintype.ofFinite _
           ∀ b M, Chart p w (e b) M → ∀ z v,
             (E b).form (res ((F.transpose (.inl p)).dualMap (C.ordinary z)) b) v =
               ∑ i, (E b).form (C.boundary (C.cut z) b)
                 (fun j => conjugateRadical (M i) (v j)))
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
          ∃ Y : AbelianVariety k, Nonempty (Lie.Power P Y (2/d)) ∧
            topologicalKrullDim Y.X.left = (2 * finrank ℚ P.E : ℕ) ∧
            Nonempty (Lie.RationalEnd Y (Matrix (Fin (2/d)) (Fin (2/d)) D')) ∧
            Lie.PowerModels P Y (2/d) ∧ Lie.PlainModels P Y (2/d) ∧
            TraceCount P d θ Q Y ∧
            ∀ v : Good N, GoodReductionAt P.A v.val ∧ GoodReductionAt Y v.val ∧
              ModelCount P d θ Q Y v := by
  obtain ⟨σ,hσ,P,d,I,Q,h,hE,hI,hQ,hev,D',dr,hz,alg,M,ha,u,hu⟩ :=
    corollary_seven_graded hw F (C.toRestriction (p := p) (w := w) E e he' hpb)
      S T spec hx he hn
  obtain ⟨Y,⟨U⟩,hY,m,plain,hg⟩ :=
    actual_power_full h.matched (fun v : Good N => ⟨(hev v).1, (hev v).2.2⟩)
  exact ⟨σ,hσ,P,d,I,Q,h,hE,hI,hQ,hev,D',dr,hz,alg,M,ha,u,Y,⟨U⟩,hY,hu Y U,m,plain,
    trace_count h.matched hQ plain (fun v : Good N => ⟨(hev v).1, (hev v).2.2⟩),hg⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.from_cochains
