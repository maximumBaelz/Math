import ESCochains
import ESAbelianTraces
import ESProperModelC

/-! Smooth proper models of Taylor's abelian power and exact residue
cardinalities. The analytic and Hecke comparison data are explicit below. -/
open CategoryTheory AlgebraicGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open MainClauses.ArithmeticGeometry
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

section
variable {N : Ideal (𝓞 k)} {θ : Operators N → ℂ}
    {P : Pair k ℂ} {d : ℕ} {Q : Place k → ℤ[X]} {Y : AbelianVariety k}


def ExactCount (P : Pair k ℂ) (d : ℕ) (θ : Operators N → ℂ)
    (Q : Place k → ℤ[X]) (Y : AbelianVariety k) : Prop :=
    ∃ (g : ℕ) (b : ℕ → ℕ) (L : ℕ → Place k → ℤ[X]),
      topologicalKrullDim P.A.X.left = g ∧ Field.IsWeilSystem g P.A.X.hom b L ∧
      ∀ v : Good N, Field.HasGoodReduction g P.A.X.hom v.val ∧
        (L 1 v.val).natDegree = 2 * g ∧ (Q v.val).eval 1 = (L 1 v.val).eval 1 ∧
        ∃ (U : Scheme.{0}) (f : U ⟶ Spec (.of (Localization.AtPrime v.val.asIdeal))),
          Field.IsModelAt g P.A.X.hom v.val f ∧
          ∃ (j : Localization.AtPrime v.val.asIdeal →ₐ[𝓞 k] k)
            (Z : Over (Spec (.of (Localization.AtPrime v.val.asIdeal))))
            (q : Y.X.left ⟶ Z.left),
            IsPullback q Y.X.hom Z.hom (Spec.map (CommRingCat.ofHom j.toRingHom)) ∧
            Smooth Z.hom ∧ IsProper Z.hom ∧
            Nonempty (Points Z.hom (IsLocalRing.residue _) ≃
              (Fin (2 / d) → Points f (IsLocalRing.residue _))) ∧
            ∃ a s : P.E, P.E.subtype a = θ (.inl v) ∧ P.E.subtype s = θ (.inr v) ∧
              ((Nat.card (Points Z.hom (IsLocalRing.residue _)) : ℚ) =
                  Algebra.norm ℚ (1 - a + v.val.asIdeal.absNorm * s) ^ 2)

theorem close_count (h : TraceCount P d θ Q Y) : ExactCount P d θ Q Y := by
  obtain ⟨g,b,L,hd,Z,hh⟩ := h
  obtain ⟨a,ε,r,ll⟩ := Results.words.2.1.2.2.1
  obtain ⟨g',_,_,W⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.1 a ε r ll k).1.2.1 P.A
  have hh' : g'=g := by exact_mod_cast W.modular.dimension.symm.trans hd
  subst g'
  refine ⟨g,b,L,hd,Z,fun v => ?_⟩
  obtain ⟨hg,hdeg,he,hc⟩ := hh v
  refine ⟨hg,hdeg,he,?_⟩
  obtain ⟨U,f,hf⟩ := hg
  obtain ⟨sm,pr⟩ := Cohomology.smooth_and_proper hf.1
  obtain ⟨j,Z',q,hq,hs,hp,e,t,s,ht,hcs,hct⟩ := hc U f hf
  exact ⟨U,f,hf,j,Z',q,hq,hs sm,hp pr,e,t,s,ht,hcs,
    hct (abelian_traces (B := P.A) W.variety Z ⟨U,f,hf⟩ hdeg)⟩

end

variable {J Z D B V R : Type} [Fintype J]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [AddCommGroup D] [Module ℂ D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
  {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k} {π : J → CF k}
  {W : B → Type} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]

variable {U Y Z₀ Y₀ : Type}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z₀] [Module ℂ Z₀] [AddCommGroup Y₀] [Module ℂ Y₀]

theorem taylor (hw : RayGenerator p w)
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
            ExactCount P d θ Q Y ∧
            ∀ v : Good N, GoodReductionAt P.A v.val ∧ GoodReductionAt Y v.val ∧
              ModelCount P d θ Q Y v := by
  obtain ⟨σ,hσ,P,d,I,Q,h,hE,hI,hQ,hev,D',dr,hz,alg,M,ha,u,Y,hpow,hY,hu,m,plain,ht,hg⟩ :=
    from_cochains hw F C E e he' hpb S T spec hx he hn
  exact ⟨σ,hσ,P,d,I,Q,h,hE,hI,hQ,hev,D',dr,hz,alg,M,ha,u,Y,hpow,hY,hu,m,plain,close_count ht,hg⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.close_count
#print axioms NumberFieldES.Taylor.taylor
