import ESPrimeTransport
import ESSmooth
import ESMatrixInertia

/-!
# Finite order of inertia on a Tate constituent at potentially good places

The abelian-variety clauses of the upstream theorem give zero monodromy
for the full family. We use the local-field dictionary and the comparison
with the full Tate representation before restricting to a constituent.

The public statement-only build gets the chosen prime in ptV and the
Results theorems from Challenge. These dependencies remain visible in
the axiom audit at the end of the file.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (Fld Qb Zb G)
open WeilDeligneTheory (ptV Pt WW LocalInertiaGroup IsAttachedWeilDeligne WeilDeligneRep₂)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open ReciprocityAllWeights.FrobeniusSemisimplicity₂ (IsWeilDeligne)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry (dual inverseTranspose)
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AutomorphicRepresentationsGL (plE)
open scoped Classical

namespace NumberFieldES.Potential

variable {k : Fld} [NumberField k] {ℓ n : ℕ} [Fact ℓ.Prime]

omit [NumberField ↥k] in
/-- The exponential in the comparison is trivial when monodromy vanishes. -/
theorem inertia_power_of_zero {p : Ideal Zb}
    {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)}
    {V : WeilDeligneRep₂ k p (PadicAlgCl ℓ) n}
    (h : IsAttachedWeilDeligne k p (matrixOf R) V) (hn : V.N = 0) :
    ∀ g ∈ p.inertia Gal(Qb/k), ∃ m : ℕ, 0 < m ∧ (R g)^m = 1 := by
  obtain ⟨F, t, hF, _, e⟩ := h
  intro g hg
  have hs : g.restrictScalars ℚ ∈ LocalInertiaGroup k p := by
    refine ⟨Ideal.mem_inertia.mpr (fun x => Ideal.mem_inertia.mp hg x), ?_⟩
    exact (k.fixingSubgroupEquiv.symm g).property
  let w : WW k p := ⟨_, inertia_mem_WW F hF _ hs⟩
  obtain ⟨m, hm, hpow⟩ := smooth_power_general V w hs
  have hw : (R g).val = V.ρ w := by
    rw [← matrixOf_restrictScalars R g]
    simpa [hn, IsNilpotent.exp_zero] using e 0 _ hs w (by simp [w])
  refine ⟨m, hm, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, hw, ← map_pow, hpow]
  rfl

private theorem transport_N {x y : Pt} (h : x = y)
    (V : WeilDeligneRep₂ x.k x.P ℂ n) :
    (h ▸ V : WeilDeligneRep₂ y.k y.P ℂ n).N = V.N := by
  subst y
  rfl

omit [NumberField ↥k] in
/-- A zero complex monodromy matrix forces the same over the coefficient field. -/
private theorem iso_zero {p : Ideal Zb} {V : WeilDeligneRep₂ k p (PadicAlgCl ℓ) n}
    {U : WeilDeligneRep₂ k p ℂ n} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (h : (V.map ι.toRingHom).Iso U) (hn : U.N = 0) : V.N = 0 := by
  obtain ⟨X, he, _⟩ := h
  have hz : (V.map ι.toRingHom).N = 0 := by
    apply X.isUnit.mul_right_inj.mp
    rw [he, hn, zero_mul, mul_zero]
  ext i j
  apply ι.injective
  have hentry : ι (V.N i j) = 0 := congrArg (fun A => A i j) hz
  rw [Matrix.zero_apply, map_zero, hentry]

/-- Compare the local-field realization of the automorphic parameter with
the Weil–Deligne representation at the chosen prolongation of v. -/
theorem zero_of_compatible
    {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)}
    {ψ : AutomorphicRepresentation.Fam k n} {B : AutomorphicTensorProduct.Isob k}
    {ι : PadicAlgCl ℓ ≃+* ℂ} {r : LocalCorrespondence.Rec}
    (forms : MainClauses.ArithmeticGeometry.Model.Forms r (RingEquiv.refl k))
    (hc : MainClauses.ArithmeticGeometry.Model.CompatibleAlong ι (RingEquiv.refl k) R ψ B)
    (v : Place k) (hn : (ψ.fin v).N = 0) :
    ∃ V, IsWeilDeligne R v V ∧ V.N = 0 := by
  obtain ⟨⟨wt, exactR⟩, comp⟩ := hc
  obtain ⟨he, _, M, hM, hExt⟩ := forms.places v
  obtain ⟨V, hv⟩ := (exactR.finite (plE (RingEquiv.refl k) v)).1
  have hi := comp v V M hM hExt hv
  have hz : V.N = 0 := iso_zero hi ((transport_N hM (M.fl (ψ.fin v))).trans hn)
  have hp : plE (RingEquiv.refl k) v = v := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [he]
    rfl
  rw [← hp]
  exact ⟨V, hv, hz⟩

/-- Finite order on full dual Tate modules. The chart comes from the given
identification of algebraic closures. -/
theorem tate_inertia_power {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec}
    (forms : MainClauses.ArithmeticGeometry.Model.Forms r (RingEquiv.refl k))
    (abel : Modularity ε r k) (ι : PadicAlgCl ℓ ≃+* ℂ)
    {A : AbelianVariety k} {v : Place k} (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (good : PotentiallyGoodAt A v)
    (c : Qb ≃ₐ[k] AlgebraicClosure k)
    {ρ : GaloisGroup k →* GL (Fin n) (PadicAlgCl ℓ)} (hρ : IsTate A ρ)
    (p : Ideal (𝓞 Qb)) [p.IsPrime] [p.LiesOver v.asIdeal] :
    ∀ g ∈ p.inertia Gal(Qb/k), ∃ m : ℕ, 0 < m ∧ (cohomology c ρ g)^m = 1 := by
  obtain ⟨a, ψ, D, W⟩ := abel A
  have hdim : n = 2 * a := by
    obtain ⟨T, hT, _⟩ := hρ
    exact hT.symm.trans ((W.modular.tate ℓ).2 T)
  subst n
  have h0 := (W.reduction v).2.mp good
  have hH := (W.cohomology ℓ ρ hρ).1
  have hchart : MainClauses.ArithmeticGeometry.Field.IsChart (RingEquiv.refl k)
      c.autCongr := by
    refine ⟨c.toRingEquiv, fun a => c.commutes a, ?_⟩
    intro g z
    change c (g (c.symm (c z))) = c (g z)
    rw [c.symm_apply_apply]
  obtain ⟨B, _, hc⟩ := (W.places ℓ _ k _ _ hH hchart).1 ι
  obtain ⟨V, hV, hN⟩ := zero_of_compatible forms hc v h0
  have hprime := (ptV k v).max
  have his : IsGalois k Qb := IsGalois.mk
  apply inertia_transport (cohomology c ρ) ((ptV k v).ov.trans (Ideal.over_def p v.asIdeal))
  exact inertia_power_of_zero (hV.resolve_right (fun bad => away bad.1)).2 hN

private theorem invtr_one {E : Type} [Field E] {g : GL (Fin n) E} :
    inverseTranspose E n g = 1 ↔ g = 1 := by
  constructor
  · intro e
    have ht : (g⁻¹).valᵀ = 1 := congrArg Units.val e
    have he : (g⁻¹).val = 1 := by
      rw [← transpose_transpose (g⁻¹).val, ht, transpose_one]
    exact inv_eq_one.mp (Units.ext he)
  · rintro rfl
    exact map_one _

/-- Scalar extension of a given Tate representation to the algebraic closure. -/
def fullTate {A : AbelianVariety k} (T : Tate ℓ A) :
    GaloisGroup k →* GL (Fin T.N) (PadicAlgCl ℓ) :=
  (Matrix.GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).comp T.ρ

theorem fullTate_isTate {A : AbelianVariety k} (T : Tate ℓ A) : IsTate A (fullTate T) :=
  ⟨T, rfl, fun _ => rfl⟩

/-- At any given Galois element, triviality on the full dual Tate representation
implies triviality on every dual constituent, regardless of the central label. -/
theorem trivial_constituent {A : AbelianVariety k} {d : ℕ} {t : Rep k ℓ n}
    (T : Tate ℓ A) (j : (Fin d → Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ]
      (Fin T.N → PadicAlgCl ℓ)) (hd : 0 < d) (hinj : Function.Injective j)
    (hj : ∀ σ x, j (fun a => (t σ).val *ᵥ x a) =
      (T.ρ σ).val.map (algebraMap _ _) *ᵥ j x)
    (σ : GaloisGroup k) (h : dual (fullTate T) σ = 1) :
    dual t.toMonoidHom σ = 1 := by
  have he : (fullTate T) σ = 1 := invtr_one.mp h
  apply invtr_one.mpr
  apply Units.ext
  apply Matrix.mulVec_injective
  funext x
  have hx := hj σ (fun _ => x)
  change _ = ((fullTate T) σ).val *ᵥ j _ at hx
  rw [he, Units.val_one, one_mulVec] at hx
  rw [Units.val_one, one_mulVec]
  exact congrFun (hinj hx) ⟨0, hd⟩

/-- A version with the precise modularity and dictionary inputs displayed. -/
theorem constituent_inertia_of_clauses {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec}
    (forms : MainClauses.ArithmeticGeometry.Model.Forms r (RingEquiv.refl k))
    (abel : Modularity ε r k) (ι : PadicAlgCl ℓ ≃+* ℂ)
    {A : AbelianVariety k} {v : Place k} (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (good : PotentiallyGoodAt A v)
    {lam : A.Centre → PadicAlgCl ℓ} {d : ℕ} {t : Rep k ℓ n}
    (ht : Constituent A lam d t) (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (p : Ideal (𝓞 Qb)) [p.IsPrime] [p.LiesOver v.asIdeal] :
    ∀ g ∈ p.inertia Gal(Qb/k), ∃ m : ℕ, 0 < m ∧ (cohomology c t.toMonoidHom g)^m = 1 := by
  obtain ⟨hd, _, T, j, hinj, hj, _⟩ := ht
  intro g hg
  obtain ⟨m, hm, he⟩ :=
    tate_inertia_power forms abel ι away good c (fullTate_isTate T) p g hg
  refine ⟨m, hm, ?_⟩
  rw [← map_pow] at he ⊢
  exact trivial_constituent T j hd hinj hj (c.autCongr (g ^ m)) he

/-- The upstream theorem, applied to the full variety, suffices for any
Tate constituent and any prolongation of the place away from ℓ. -/
theorem constituent_inertia {A : AbelianVariety k} {v : Place k}
    (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (good : PotentiallyGoodAt A v)
    {lam : A.Centre → PadicAlgCl ℓ} {d : ℕ} {t : Rep k ℓ n}
    (ht : Constituent A lam d t) (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (p : Ideal (𝓞 Qb)) [p.IsPrime] [p.LiesOver v.asIdeal] :
    ∀ g ∈ p.inertia Gal(Qb/k), ∃ m : ℕ, 0 < m ∧ (cohomology c t.toMonoidHom g)^m = 1 := by
  obtain ⟨a, ε, r, ll⟩ := Results.words.2.1.2.2.1
  have forms := (Results.words.2.2.2.2.1 a ε r ll k k (RingEquiv.refl k)).1
  have h := Results.weights_zero_one_iff_abelian_varieties
  have abel := (h.2.1 a ε r ll k).1.2.1
  obtain ⟨ι⟩ := (h.2.2.2.1 k).1.complex ℓ
  exact constituent_inertia_of_clauses forms abel ι away good ht c p

end NumberFieldES.Potential

#print axioms NumberFieldES.Potential.inertia_power_of_zero
#print axioms NumberFieldES.Potential.zero_of_compatible
#print axioms NumberFieldES.Potential.trivial_constituent
#print axioms NumberFieldES.Potential.constituent_inertia_of_clauses
#print axioms NumberFieldES.Potential.constituent_inertia