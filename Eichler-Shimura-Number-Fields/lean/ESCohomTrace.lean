import ESExteriorCountD

/-!
# Frobenius traces on the chosen geometric fibre

The Weil system gives its characteristic polynomials in a model over
the algebraic closure of the base field. Transporting the representation
to the chosen algebraic closure of ℚ identifies the matrices with
pullbacks on the same spaces that carry the cup product.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField Polynomial CategoryTheory AlgebraicGeometry
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped Classical
namespace NumberFieldES.Taylor
variable {k : Fld} [NumberField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
    {d : ℕ} {b : ℕ → ℕ} {L : ℕ → Place k → ℤ[X]} {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}

open Matrix in
/-- Evaluate a polynomial on a complex matrix before taking its determinant. -/
private theorem det_aeval {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]) :
    (aeval M p).det = (M.charpoly.roots.map fun z => p.eval z).prod := by
  have hc : M.charpoly.roots.card = Fintype.card (Fin n) :=
    IsAlgClosed.card_roots_eq_natDegree.trans M.charpoly_natDegree_eq_dim
  have hs := IsAlgClosed.splits p
  induction hs using Submonoid.closure_induction with
  | mem p hp =>
    obtain (⟨r,rfl⟩ | ⟨r,rfl⟩) := hp
    · rw [aeval_C]
      change (Matrix.scalar _ r).det = _
      simp [hc]
    · rw [← sub_neg_eq_add, ← map_neg, map_sub,aeval_C,aeval_X]
      change (M - Matrix.scalar _ (-r)).det = _
      rw [← neg_sub, Matrix.det_neg, ← Matrix.eval_charpoly,
        (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic M.charpoly_monic]
      have h := Multiset.prod_map_neg (M.charpoly.roots.map (-r - ·))
      simp only [Multiset.map_map,Function.comp_def,neg_sub,Multiset.card_map,hc] at h
      simpa using h.symm
  | one => simp
  | mul p q _ _ hp hq =>
    rw [map_mul,det_mul,hp,hq]
    simp only [eval_mul,Multiset.prod_map_mul]

private theorem cp_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (M ^ m).charpoly.roots = M.charpoly.roots.map (· ^ m) := by
  have h : (M ^ m).charpoly = ((M.charpoly.roots.map (· ^ m)).map (X - C ·)).prod := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly,eval_multiset_prod]
    have he := det_aeval M (C t - X^m)
    rw [map_sub,aeval_C,map_pow,aeval_X] at he
    change (Matrix.scalar _ t - M ^ m).det = _ at he
    simpa [Function.comp_def] using he
  rw [h,roots_multiset_prod_X_sub_C]

variable {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
theorem trace_of_poly {n : ℕ} (B : Module.Basis (Fin n) ℚ_[ℓ] V) (T : Module.End ℚ_[ℓ] V)
    (ι : PadicAlgCl ℓ ≃+* ℂ) (Q : ℤ[X])
    (h : ((LinearMap.toMatrix B B T).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).charpoly =
      Q.map (Int.castRingHom _)) (m : ℕ) :
    ((Q.aroots ℂ).map (·^m)).sum =
      ι (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (LinearMap.trace ℚ_[ℓ] V (T ^ m))) := by
  let ι' := ι.toRingHom.comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  let M := LinearMap.toMatrix B B T
  have hc : (M.map ι').charpoly = Q.map (algebraMap ℤ ℂ) := by
    rw [Matrix.charpoly_map] at h ⊢
    have hs := congrArg (Polynomial.map ι.toRingHom) h
    rw [Polynomial.map_map,Polynomial.map_map] at hs
    rw [show (ι.toRingHom.comp (Int.castRingHom _)) = algebraMap ℤ ℂ from Subsingleton.elim _ _] at hs
    exact hs
  change (((Q.map _).roots.map (·^m)).sum) = ι' _
  rw [← hc, ← cp_pow, ← Matrix.trace_eq_sum_roots_charpoly,
    LinearMap.trace_eq_matrix_trace _ B,← LinearMap.toMatrix_pow, AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (map_pow ι'.mapMatrix M m).symm
/-- Change algebraic closures without changing the underlying scheme. -/
theorem cohom_chart (hX : IsVariety d f)
    (c : Qb ≃ₐ[k] AlgebraicClosure k) {n : ℕ}
    {ρ : Gal(AlgebraicClosure k/k) →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)}
    {i : ℕ} (hρ : IsCohomology f i ρ) :
    IsCohomology f i (ρ.comp c.autCongr.toMonoidHom) := by
  obtain ⟨a, ε, r, ll⟩ := Results.words.2.1.2.2.1
  have h := Results.weight_monodromy_theorem.1.2.2.2 k X f d hX
  have T := (Results.hasse_weil_smooth_proper.2.2.2.1.2.1.2.2 k).2.2 a ε r ll
  have G := (T.2.2.2.2.2 X f d h).2.1 k (RingEquiv.refl k)
  have hchart : MainClauses.ArithmeticGeometry.Field.IsChart (RingEquiv.refl k)
      c.autCongr := by
    refine ⟨c.toRingEquiv, fun a => c.commutes a, ?_⟩
    intro g z
    change c (g (c.symm (c z))) = c (g z)
    rw [c.symm_apply_apply]
  have e : Field.toModel f (RingEquiv.refl k) = f := by
    change f ≫ Spec.map (𝟙 (CommRingCat.of k)) = _
    rw [Spec.map_id, Category.comp_id]
  have hd := (G.2.2 c.autCongr hchart ℓ n i ρ).mp hρ
  rw [e] at hd
  exact hd

theorem cohom_dimension (hX : IsVariety d f) (Z : Field.IsWeilSystem d f b L)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    Module.Finite ℚ_[ℓ] (Projector.Cohomology f ℓ i) ∧
      Module.finrank ℚ_[ℓ] (Projector.Cohomology f ℓ i) = b i := by
  obtain ⟨c⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k).1.closure
  obtain ⟨ρ,hρ⟩ := Z.cohomology ℓ i
  obtain ⟨B,_⟩ := cohom_chart hX c hρ
  exact ⟨Module.Finite.of_basis B,(Module.finrank_eq_card_basis B).trans (Fintype.card_fin _)⟩

lemma cohom_frob_charpoly (hX : IsVariety d f) (Z : Field.IsWeilSystem d f b L)
    (hv : Field.HasGoodReduction d f v) (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (i : ℕ) (p : Ideal (𝓞 Qb)) (g : Gal(Qb/k)) (hm : p.IsMaximal) (ho : p.LiesOver v.asIdeal)
    (hf : ∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ p) :
    ∃ B : Module.Basis (Fin (b i)) ℚ_[ℓ] (Projector.Cohomology f ℓ i),
      ((LinearMap.toMatrix B B (Projector.galois f ℓ i g⁻¹)).map
        (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).charpoly = (L i v).map (Int.castRingHom _) := by
  obtain ⟨c⟩ := (Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k).1.closure
  obtain ⟨ρ,hρ⟩ := Z.cohomology ℓ i
  obtain ⟨B,hB⟩ := cohom_chart hX c hρ
  have hp := (Z.independent ℓ i _ _ hρ).2.2 v hv away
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
  refine ⟨B,?_⟩
  have eq := congrArg Matrix.charpoly (hB g⁻¹)
  refine eq.symm.trans ?_
  change (ρ (c.autCongr g⁻¹)).val.charpoly = _
  rw [map_inv]
  exact (hp p' hmax' hover').2 _ hφ

/-- For one fixed arithmetic Frobenius g, all the power sums come from the
same geometric Frobenius g⁻¹ on the chosen base change. -/
theorem frob_trace (hX : IsVariety d f) (Z : Field.IsWeilSystem d f b L)
    (hv : Field.HasGoodReduction d f v) (away : (ℓ : 𝓞 k) ∉ v.asIdeal)
    (ι : PadicAlgCl ℓ ≃+* ℂ) (i m : ℕ) (p : Ideal (𝓞 Qb)) (g : Gal(Qb/k))
    (hm : p.IsMaximal) (ho : p.LiesOver v.asIdeal)
    (hf : ∀ x : 𝓞 Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ p) :
    (((L i v).aroots ℂ).map (· ^ m)).sum =
      ι (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
        (LinearMap.trace ℚ_[ℓ] _ (Projector.galois f ℓ i g⁻¹ ^ m))) := by
  obtain ⟨B,hB⟩ := cohom_frob_charpoly hX Z hv away i p g hm ho hf
  exact trace_of_poly B (Projector.galois f ℓ i g⁻¹) ι _ hB m

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.trace_of_poly
#print axioms NumberFieldES.Taylor.cohom_dimension
#print axioms NumberFieldES.Taylor.frob_trace
