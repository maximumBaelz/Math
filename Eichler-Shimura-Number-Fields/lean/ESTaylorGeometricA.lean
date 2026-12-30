import ESPlainA
import ESExteriorCountD

/-!
Taylor's abelian power and its norm-square count using the upstream
étale trace formula. At each good place, the only remaining condition in
the count is the comparison of traces on exterior powers of H¹ with those
on Hⁱ, for a single simultaneous system of Frobenius polynomials.
-/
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


def TraceCount (P : Pair k ℂ) (d : ℕ) (θ : Operators N → ℂ)
    (Q : Place k → ℤ[X]) (Y : AbelianVariety k) : Prop :=
    ∃ (g : ℕ) (b : ℕ → ℕ) (L : ℕ → Place k → ℤ[X]),
      topologicalKrullDim P.A.X.left = g ∧ Field.IsWeilSystem g P.A.X.hom b L ∧
      ∀ v : Good N, Field.HasGoodReduction g P.A.X.hom v.val ∧
        (L 1 v.val).natDegree = 2 * g ∧ (Q v.val).eval 1 = (L 1 v.val).eval 1 ∧
        ∀ (U : Scheme.{0}) (f : U ⟶ Spec (.of (Localization.AtPrime v.val.asIdeal))),
          Field.IsModelAt g P.A.X.hom v.val f →
          ∃ (j : Localization.AtPrime v.val.asIdeal →ₐ[𝓞 k] k)
            (Z : Over (Spec (.of (Localization.AtPrime v.val.asIdeal))))
            (q : Y.X.left ⟶ Z.left),
            IsPullback q Y.X.hom Z.hom (Spec.map (CommRingCat.ofHom j.toRingHom)) ∧
            (Smooth f → Smooth Z.hom) ∧ (IsProper f → IsProper Z.hom) ∧
            Nonempty (Points Z.hom (IsLocalRing.residue _) ≃
              (Fin (2 / d) → Points f (IsLocalRing.residue _))) ∧
            ∃ a s : P.E, P.E.subtype a = θ (.inl v) ∧ P.E.subtype s = θ (.inr v) ∧
              (ExteriorTraces g (fun i => L i v.val) →
                (Nat.card (Points Z.hom (IsLocalRing.residue _)) : ℚ) =
                  Algebra.norm ℚ (1 - a + v.val.asIdeal.absNorm * s) ^ 2)

theorem trace_count {σ : CF k} (h : MatchedData σ P d) (hQ : IsEulerProduct P.A Q)
    (m : Lie.PlainModels P Y (2 / d))
    (hv : ∀ v : Good N, (σ.f.loc v.val).Sph ∧ NormCount P d θ Q v) :
    TraceCount P d θ Q Y := by
  obtain ⟨g,b,L,hg,hL,hvL⟩ := points_from_traces h.1 hQ
  refine ⟨g,b,L,hg,hL,fun v => ?_⟩
  obtain ⟨hsph,a,s,ha,hs,_,_,hn⟩ := hv v
  obtain ⟨hred,hdeg,he,hcount⟩ := hvL v.val hsph
  refine ⟨hred,hdeg,he,fun U f hf => ?_⟩
  obtain ⟨j,p,hp⟩ := hf.2
  obtain ⟨Z,q,hq,hsmo,hprop,⟨e⟩⟩ := m.count j.toRingHom f p hp (IsLocalRing.residue _)
  exact ⟨j,Z,q,hq,hsmo,hprop,⟨e⟩,a,s,ha,hs,fun ht => hn _ _ e (hcount U f hf ht)⟩

theorem actual_power_full {σ : CF k} (h : MatchedData σ P d)
    (hv : ∀ v : Good N, (σ.f.loc v.val).Sph ∧ NormCount P d θ Q v) :
    ∃ Y : AbelianVariety k, Nonempty (Lie.Power P Y (2/d)) ∧
      topologicalKrullDim Y.X.left = (2 * finrank ℚ P.E : ℕ) ∧
      Lie.PowerModels P Y (2/d) ∧ Lie.PlainModels P Y (2/d) ∧
      ∀ v : Good N, GoodReductionAt P.A v.val ∧ GoodReductionAt Y v.val ∧
        ModelCount P d θ Q Y v := by
  obtain ⟨hb,_,_,_,idx,_,hd,_,hg,_⟩ := h
  have facts := Results.weights_zero_one_iff_abelian_varieties.2.2.2.2.1
  obtain ⟨Y,⟨U⟩,m,plain⟩ := Lie.full_power hd P
  have he : (2 / d) * d = 2 := by rcases hd with rfl | rfl <;> decide
  refine ⟨Y,⟨U⟩,?_,m,plain,fun v => ?_⟩
  · rw [U.dimension facts idx, hg, ← Nat.cast_mul, ← mul_assoc, he]
  have gb := (Conductor.good_iff_sph hb v.val).mpr (hv v).1
  have hc := model_count m (hv v).2
  refine ⟨gb,?_,hc⟩
  obtain ⟨B,p,hp⟩ := gb
  obtain ⟨Z,q,hq,_⟩ := hc B p hp
  exact ⟨Z,q,hq⟩
end
variable {J H C L D B V R : Type} [Fintype J]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
  {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k} {π : J → CF k}
  {A : Comparison (Operators N) H C L D}

theorem corollary_seven_geometric (hw : RayGenerator p w)
    (G : Boundary A B (.inl p) w (Ideal.absNorm p.val.asIdeal))
    (S : Spectrum A J V R (fun j => eigenvalues N (π j))) (D₀ : ResidualAt S p)
    (spec : ∀ j, (π j).rk = 2 ∧ AutomorphicRepresentationsGL.Cen (π j).f.1 0 ∧
      (π j).f.Wt (fun _ _ => 0) ∧ ∀ v : Place k, LocalVector (π j) v (multiplicity v.asIdeal N))
    {θ : Operators N → ℂ} {x : H} (hx : x ≠ 0) (he : ∀ i, A.ordinary i x = θ i • x)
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
    corollary_seven hw G S D₀ spec hx he hn
  obtain ⟨Y,⟨U⟩,hY,m,plain,hg⟩ :=
    actual_power_full h.matched (fun v : Good N => ⟨(hev v).1, (hev v).2.2⟩)
  exact ⟨σ,hσ,P,d,I,Q,h,hE,hI,hQ,hev,D',dr,hz,alg,M,ha,u,Y,⟨U⟩,hY,hu Y U,m,plain,
    trace_count h.matched hQ plain (fun v : Good N => ⟨(hev v).1, (hev v).2.2⟩),hg⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.corollary_seven_geometric