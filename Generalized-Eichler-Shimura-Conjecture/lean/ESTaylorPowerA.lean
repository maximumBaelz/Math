import ESTaylorFinal
import ESConductorSupport
import ESPowerModelsB

/-!
The power is a genuine abelian variety. Its good models are obtained by
forming one or two copies of an abelian scheme. The finite-field identity
for the original factor is displayed separately wherever it is used.
-/
open CategoryTheory AlgebraicGeometry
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

section
variable {N : Ideal (𝓞 k)} {θ : Operators N → ℂ}
    {P : Pair k ℂ} {d : ℕ} {Q : Place k → ℤ[X]} {Y : AbelianVariety k}

/-- A model of the power and its point count, for a specified good model
of the original simple factor. -/
def ModelCount (P : Pair k ℂ) (d : ℕ) (θ : Operators N → ℂ)
    (Q : Place k → ℤ[X]) (Y : AbelianVariety k) (v : Good N) : Prop :=
  ∀ (B : AbelianScheme (ringAt v.val)) (p : P.A.X.left ⟶ B.X.left),
    IsBaseChange (ringAt v.val).subtype B.X P.A.X p →
    ∃ (Z : AbelianScheme (ringAt v.val)) (q : Y.X.left ⟶ Z.X.left),
      IsBaseChange (ringAt v.val).subtype Z.X Y.X q ∧
      Nat.card (Lie.residuePoints Z) = Nat.card (Lie.residuePoints B) ^ (2 / d) ∧
      ∃ a s : P.E, P.E.subtype a = θ (.inl v) ∧ P.E.subtype s = θ (.inr v) ∧
        ((Nat.card (Lie.residuePoints B) : ℤ) = (Q v.val).eval 1 →
          (Nat.card (Lie.residuePoints Z) : ℚ) =
            Algebra.norm ℚ (1 - a + v.val.asIdeal.absNorm * s) ^ 2)

theorem model_count (U : Lie.PowerModels P Y (2 / d)) {v : Good N}
    (h : NormCount P d θ Q v) : ModelCount P d θ Q Y v := by
  intro B p hp
  obtain ⟨Z,q,hq,he⟩ := U.fibre B p hp
  obtain ⟨a,s,ha,hs,_,hn,_⟩ := h
  refine ⟨Z,q,hq,he,a,s,ha,hs,?_⟩
  intro hc
  rw [he, Nat.cast_pow]
  rw [← hc] at hn
  simpa using hn

theorem actual_power {σ : CF k} (h : MatchedData σ P d)
    (hv : ∀ v : Good N, (σ.f.loc v.val).Sph ∧ NormCount P d θ Q v) :
    ∃ Y : AbelianVariety k, Nonempty (Lie.Power P Y (2/d)) ∧
      topologicalKrullDim Y.X.left = (2 * finrank ℚ P.E : ℕ) ∧
      Lie.PowerModels P Y (2/d) ∧
      ∀ v : Good N, GoodReductionAt P.A v.val ∧ GoodReductionAt Y v.val ∧
        ModelCount P d θ Q Y v := by
  obtain ⟨hb,_,_,_,idx,_,hd,_,hg,_⟩ := h
  have facts := Results.weights_zero_one_iff_abelian_varieties.2.2.2.2.1
  obtain ⟨Y,U,hY,m⟩ := Lie.exists_power facts hd idx hg
  refine ⟨Y,U,hY,m,fun v => ?_⟩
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

theorem corollary_seven_power (hw : RayGenerator p w)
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
            Lie.PowerModels P Y (2/d) ∧
            ∀ v : Good N, GoodReductionAt P.A v.val ∧ GoodReductionAt Y v.val ∧
              ModelCount P d θ Q Y v := by
  obtain ⟨σ,hσ,P,d,I,Q,h,hE,hI,hQ,hev,D',dr,hz,alg,M,ha,u,hu⟩ :=
    corollary_seven hw G S D₀ spec hx he hn
  obtain ⟨Y,⟨U⟩,hY,m,hg⟩ :=
    actual_power h.matched (fun v : Good N => ⟨(hev v).1, (hev v).2.2⟩)
  exact ⟨σ,hσ,P,d,I,Q,h,hE,hI,hQ,hev,D',dr,hz,alg,M,ha,u,Y,⟨U⟩,hY,hu Y U,m,hg⟩
end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.model_count
#print axioms NumberFieldES.Taylor.actual_power
#print axioms NumberFieldES.Taylor.corollary_seven_power