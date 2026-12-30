import ESSmooth

/-!
# Comparing the chosen global inertia group with local restriction

A model in the automorphic dictionary identifies the local Weil group with
the closure of the old Frobenius lifts. A degree minus one element makes the
group nontrivial. Hence some Frobenius lift exists, and the elementary
congruence argument then places every inertia element in this group.

The embedding in the model and the one in the given local restriction agree
on the base field. Normality of the algebraic closure supplies a single
change of coordinates that works on all of inertia.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField IsDedekindDomain
open CharactersWithLocalConditions (Fld Qb G Zb IsFrob)
open WeilDeligneTheory (ptV LocalInertiaGroup WW)
open LocalCorrespondence (lf LocalFieldModel)
open MainClauses.ArithmeticGeometry.Place (Words IsRestriction)
open MainClauses.AbelianCuspForms (Rep Place)

namespace NumberFieldES

private theorem factor_embeddings {k : Fld} {B : Type} [Field B]
    (i : Qb →+* B) (j : AlgebraicClosure k →+* B)
    (h : ∀ a : k, i a = j (algebraMap k _ a)) :
    ∃ c : Qb ≃ₐ[k] AlgebraicClosure k, ∀ x, j (c x) = i x := by
  let : IsAlgClosure k Qb :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  let e : Qb ≃ₐ[k] AlgebraicClosure k := IsAlgClosure.equiv _ _ _
  let : Algebra (AlgebraicClosure k) B := j.toAlgebra
  let : Algebra k B := (j.comp (algebraMap k _)).toAlgebra
  let : IsScalarTower k (AlgebraicClosure k) B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : AlgebraicClosure k →ₐ[k] B :=
    { i.comp e.symm.toRingEquiv.toRingHom with
      commutes' := by
        intro a
        change i (e.symm (algebraMap k _ a)) = j (algebraMap k _ a)
        rw [e.symm.commutes]
        exact h a }
  refine ⟨e.trans (f.restrictNormal' (AlgebraicClosure k)), fun x => ?_⟩
  have he := f.restrictNormal_commutes (AlgebraicClosure k) (e x)
  refine he.trans ?_
  change i (e.symm (e x)) = i x
  rw [e.symm_apply_apply]

private theorem model_inertia {x : LocalCorrespondence.LF} (M : LocalFieldModel x)
    (h : ∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1) :
    ∀ g ∈ LocalInertiaGroup M.pt.k M.pt.P, g ∈ M.pt.W := by
  obtain ⟨Φ, hΦ⟩ := h
  have hne : M.θ Φ ≠ 1 := by
    intro he
    have he' : Φ = 1 := M.θ.injective (he.trans M.θ.map_one.symm)
    rw [he'] at hΦ
    exact (show (0 : ℤ) ≠ -1 by decide) hΦ
  have hF : ∃ g, IsFrob M.pt.k M.pt.P g := by
    by_contra! hf
    have hempty : M.pt.W ≤ ⊥ := (Subgroup.closure_le _).mpr fun g hg => (hf g hg).elim
    exact hne (Subtype.ext (Subgroup.mem_bot.mp (hempty (M.θ Φ).property)))
  obtain ⟨F, hF⟩ := hF
  exact inertia_mem_WW F⁻¹ (by simpa)

theorem inertia_restriction {k : Fld} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime]
    {rec : LocalCorrespondence.Rec}
    (forms : MainClauses.ArithmeticGeometry.Model.Forms rec (RingEquiv.refl k))
    (words : Words k)
    {t : Gal(AlgebraicClosure k/k) →* GL (Fin r) (PadicAlgCl ℓ)}
    {v : Place k} {R : Gal((lf v).Kb/(lf v).K) →* GL (Fin r) (PadicAlgCl ℓ)}
    (hr : IsRestriction t v R) :
    ∃ c : Qb ≃ₐ[k] AlgebraicClosure k, ∀ σ ∈ (ptV k v).P.inertia Gal(Qb/k),
      ∃ τ, R τ = t (c.autCongr σ) := by
  obtain ⟨hv, _, M, hM, hE⟩ := forms.places v
  have hv' : AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v = v := by
    apply HeightOneSpectrum.ext
    rw [hv]
    exact Ideal.ext fun z => Iff.rfl
  unfold WeilDeligneDictionary.ptOf at hM
  rw [hv'] at hM
  have hk : M.pt.k = k := congrArg WeilDeligneTheory.Pt.k hM
  have hp : M.pt.P = (ptV k v).P := congrArg WeilDeligneTheory.Pt.P hM
  obtain ⟨j, hj, he⟩ := hr
  have hall (a : k) : M.ι a = j (algebraMap k _ a) := by
    let b : M.pt.k := ⟨a.val, hk.symm ▸ a.property⟩
    have hb := M.alg b
    rw [hE b a rfl] at hb
    exact hb.trans (hj a).symm
  obtain ⟨c, hc⟩ := factor_embeddings M.ι j hall
  refine ⟨c, ?_⟩
  intro σ hσ
  have hin : σ.restrictScalars ℚ ∈ LocalInertiaGroup M.pt.k M.pt.P := by
    rw [hk, hp]
    refine ⟨Ideal.mem_inertia.mpr (fun x => Ideal.mem_inertia.mp hσ x), ?_⟩
    exact (k.fixingSubgroupEquiv.symm σ).property
  let u : M.pt.W := ⟨σ.restrictScalars ℚ, model_inertia M (words.1 v) _ hin⟩
  let w := M.θ.symm u
  refine ⟨w.val.1, he _ _ ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := c.surjective z
  have hw := M.eq w y
  rw [show M.θ w = u from M.θ.apply_symm_apply u] at hw
  have heq : c.autCongr σ (c y) = c (σ y) := by
    change c (σ (c.symm (c y))) = _
    rw [c.symm_apply_apply]
  rw [heq, hc, hc]
  exact hw

theorem lift_all (k : Fld) [NumberField k] :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : Rep k ℓ 2) (v : Place k) R,
      IsRestriction t.toMonoidHom v R →
      ∃ c : Qb ≃ₐ[k] AlgebraicClosure k, ∀ g ∈ (ptV k v).P.inertia Gal(Qb/k),
        ∃ u, R u = t (c.autCongr g) := by
  intro ℓ hℓ t v R hR
  obtain ⟨a, ε, rec, hl⟩ := Results.words.2.1.2.2.1
  have hf := (Results.words.2.2.2.2.1 a ε rec hl k k (RingEquiv.refl k)).1
  have hw := Results.words.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 k
  exact inertia_restriction hf hw hR

end NumberFieldES
