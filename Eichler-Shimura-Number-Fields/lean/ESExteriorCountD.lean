import ESTaylorPowerA
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open NumberField Polynomial CategoryTheory AlgebraicGeometry
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped Classical
namespace NumberFieldES.Taylor
variable {k : Fld} [NumberField k]

lemma alternate_one {g : ℕ} {P : ℕ → ℤ[X]} (hm : (P 1).Monic)
    (hd : (P 1).natDegree = 2*g)
    (he : ∀ i ∈ Finset.range (2*g+1), ((P i).aroots ℂ).sum = ((P 1).aroots ℂ).esymm i) :
    alternating g (fun i => (P i).aroots ℂ) 1 = (((P 1).eval 1 : ℤ) : ℂ) := by
  let s := (P 1).aroots ℂ
  have card : s.card = 2*g := IsAlgClosed.card_aroots_eq_natDegree.trans hd
  have eq := Multiset.prod_X_sub_X_eq_sum_esymm s
  have poly : (s.map fun x => X - C x).prod = (P 1).map (algebraMap ℤ ℂ) :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hm.map _) IsAlgClosed.card_roots_eq_natDegree
  rw [poly, card] at eq
  rw [← show ((P 1).map (algebraMap ℤ ℂ)).eval 1 = (((P 1).eval 1 : ℤ) : ℂ) by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_one]; rfl, eq, eval_finsetSum]
  unfold alternating
  apply Finset.sum_congr rfl
  intro i hi
  simpa [s] using congrArg (fun z : ℂ => (-1)^i * z) (he i hi)

lemma euler_eval {n ℓ : ℕ} [Fact ℓ.Prime] {v : Place k} {Q P : ℤ[X]}
    (ex : Exist k) (c : Qb ≃ₐ[k] AlgebraicClosure k)
    (H : GaloisGroup k →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (h : HasEulerFactor (H.comp c.autCongr.toMonoidHom) v (Q.map (Int.castRingHom _)))
    (hc : MainClauses.ArithmeticGeometry.Etale.HasPolynomial H v P)
    (hi : ∀ 𝔓 : Ideal (𝓞 Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      ∀ t ∈ 𝔓.inertia Gal(Qb/k), (H.comp c.autCongr.toMonoidHom) t = 1) :
    Q.eval 1 = P.eval 1 := by
  obtain ⟨p, g, hmax, hover, hf⟩ := ex.frobenius v
  let e : 𝓞 (AlgebraicClosure k) ≃ₐ[𝓞 k] 𝓞 Qb := RingOfIntegers.mapAlgEquiv c.symm
  let p' := p.comap e.toAlgHom
  have hmax' : p'.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toAlgHom e.surjective
  have hover' : p'.LiesOver v.asIdeal := inferInstanceAs ((p.comap e.toAlgHom).LiesOver v.asIdeal)
  have hφ (x : 𝓞 (AlgebraicClosure k)) :
      (c.autCongr g) • x - x ^ Ideal.absNorm v.asIdeal ∈ p' := by
    have eh : e (c.autCongr g • x) = g • e x := by
      apply RingOfIntegers.ext
      change c.symm (c (g (c.symm (x : AlgebraicClosure k)))) = g (c.symm _)
      rw [c.symm_apply_apply]
    change e (_ - _) ∈ p
    rw [map_sub, map_pow, eh]
    exact hf _
  let R := H.comp c.autCongr.toMonoidHom
  have hchar : (R g⁻¹).val.charpoly = P.map (Int.castRingHom (PadicAlgCl ℓ)) := by
    change (H (c.autCongr _)).val.charpoly = _
    rw [map_inv]
    exact (hc p' hmax' hover').2 _ hφ
  obtain ⟨hM, he⟩ := h p hmax hover g hf
  have hW : FontaineMazurTheory.fixedVectors R (p.inertia Gal(Qb/k)) = ⊤ := by
    apply top_unique
    intro x _ t ht
    rw [hi p hmax hover t ht]
    exact Matrix.one_mulVec x
  have evt := (he 1).trans ((full_fixed_eval (R g⁻¹).val _ hW hM).trans
    (congrArg (fun T : (PadicAlgCl ℓ)[X] => T.eval 1) hchar))
  rw [Polynomial.eval_map, Polynomial.eval_map, eval₂_at_one, eval₂_at_one] at evt
  exact (Int.cast_injective (α := PadicAlgCl ℓ)) evt

open AutomorphicTensorProduct (CF)
open MainClauses.ArithmeticGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)

/-- Only the trace assertion in each separate exterior degree is used.
No counts, alternating sum or special-value identity appear in this input. -/
def ExteriorTraces (g : ℕ) (L : ℕ → ℤ[X]) : Prop :=
  ∀ i ∈ Finset.range (2*g+1), ((L i).aroots ℂ).sum = ((L 1).aroots ℂ).esymm i

theorem points_from_traces {P : Pair k ℂ} {π : CF k} {Q : Place k → ℤ[X]}
    (hb : Belongs P π) (hQ : IsEulerProduct P.A Q) :
    ∃ (g : ℕ) (b : ℕ → ℕ) (L : ℕ → Place k → ℤ[X]),
      topologicalKrullDim P.A.X.left = g ∧ Field.IsWeilSystem g P.A.X.hom b L ∧
      ∀ v : Place k, (π.f.loc v).Sph → Field.HasGoodReduction g P.A.X.hom v ∧
        (L 1 v).natDegree = 2 * g ∧ (Q v).eval 1 = (L 1 v).eval 1 ∧
        ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))),
          Field.IsModelAt g P.A.X.hom v f →
          ExteriorTraces g (fun i => L i v) →
          (Nat.card (Points f (IsLocalRing.residue _)) : ℤ) = (Q v).eval 1 := by
  obtain ⟨a, ε, r, ll⟩ := Results.words.2.1.2.2.1
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex,loc,_⟩ := h.2.2.2.1 k
  obtain ⟨c⟩ := ex.closure
  obtain ⟨g,ψ,D,W⟩ := (h.2.1 a ε r ll k).1.2.1 P.A
  obtain ⟨b,L,Z,_⟩ := Results.hasse_weil_smooth_proper.1 a ε r ll k _ _ _ W.variety
  refine ⟨g,b,L,W.modular.dimension,Z,fun v hs => ?_⟩
  have hg := (W.model v).mp ((Conductor.good_iff_sph hb v).mpr hs)
  obtain ⟨ℓ,hℓ,away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ρ,hρ⟩ := (W.modular.tate ℓ).1
  obtain ⟨hr,_,hp⟩ := Z.independent ℓ 1 _ _ (W.cohomology ℓ ρ hρ).1
  have hG := ((loc P π hb).1 v).1.tate ℓ c (2*g) ρ hρ
  obtain ⟨mon,deg⟩ := Z.monic 1 v hg
  have hdeg := deg.trans hr.symm
  have hev := euler_eval ex c _ (hQ v ℓ c _ ρ hρ away) (hp v hg away)
    (fun p m o => (hG.1 away p m o).mp hs)
  refine ⟨hg,hdeg,hev,fun Y f hf he => ?_⟩
  have ht := Z.count v _ f hf 1 _ (RingHom.id _) (by simp)
  rw [alternate_one mon hdeg he] at ht
  rw [hev]
  exact_mod_cast ht

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.points_from_traces
#print axioms NumberFieldES.Taylor.euler_eval
#print axioms AbelianMotives.ClassicalResults₂.WeightOneSystems.Exist
#print axioms NumberFieldES.Lie.Power.dimension