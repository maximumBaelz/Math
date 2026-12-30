import ESFixedFibre
import ESAnyDet
import LieOrderB

/-!
# Matched inertial and geometric determinants

Specialize the cyclotomic determinant on the Tate module at a common
arithmetic Frobenius and pass to its inverse for cohomology. This gives
the determinant of geometric Frobenius on the very same complex Weil
parameter on which the inertial determinant is trivial.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField Matrix
open CharactersWithLocalConditions (Fld G Qb Zb IsFrob)
open WeilDeligneTheory (ptV Pt WeilDeligneRep₂ LocalInertiaGroup)
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open AutomorphicTensorProduct (CF)
open FontaineMazurTheory.Automorphy.CMFields (matrixOf)
open NumberFieldES.Conductor (J exp_nil_det any_inertial_det)
open scoped Classical
namespace NumberFieldES.Ramification
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k} {v : Place k}
    {ℓ : ℕ} [Fact ℓ.Prime]

theorem common_cyclo (c : Qb ≃ₐ[k] AlgebraicClosure k)
    {p : Ideal (𝓞 Qb)} [p.IsPrime] (away : (ℓ : 𝓞 Qb) ∉ p)
    (σ : Gal(Qb/k)) (m : ℕ) (hi : ∀ x : Zb, σ • x - x ^ m ∈ p) :
    ESDeter.cyclo k ℓ (c.autCongr σ) = m := by
  let f : 𝓞 (AlgebraicClosure k) →+* 𝓞 Qb := (RingOfIntegers.mapAlgEquiv c.symm).toRingEquiv.toRingHom
  let q := p.comap f
  have hq : (ℓ : 𝓞 (AlgebraicClosure k)) ∉ q := by
    change f _ ∉ p
    rwa [map_natCast]
  have hh : ∀ x : 𝓞 (AlgebraicClosure k), (c.autCongr σ) • x - x ^ m ∈ q := by
    intro x
    have he : f ((c.autCongr σ) • x) = σ • f x := by
      apply RingOfIntegers.coe_injective
      change c.symm (c (σ (c.symm (x : AlgebraicClosure k)))) = σ (c.symm (x : AlgebraicClosure k))
      rw [c.symm_apply_apply]
    change f _ ∈ p
    rw [map_sub, map_pow, he]
    exact hi (f x)
  change algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
    (cyclotomicCharacter (AlgebraicClosure k) ℓ (c.autCongr σ).toRingEquiv).val = _
  rw [ESDeter.cyclotomic_eval q hq _ m hh, map_natCast]

theorem det_matrix_geometric {t : Rep k ℓ 2}
    (hdet : ∀ σ, (t σ).val.det = ESDeter.cyclo k ℓ σ)
    (c : Qb ≃ₐ[k] AlgebraicClosure k) {p : Ideal Zb} [p.IsPrime]
    (away : (ℓ : 𝓞 Qb) ∉ p) {F : G} (hF : IsFrob k p F) :
    (matrixOf (cohomology c t.toMonoidHom) F⁻¹).det = Nat.card (𝓞 k ⧸ p.under (𝓞 k)) := by
  let σ : Gal(Qb/k) := k.fixingSubgroupEquiv ⟨F,hF.1⟩
  have he : (σ⁻¹).restrictScalars ℚ = F⁻¹ := rfl
  rw [← he, matrixOf_restrictScalars]
  change (((t (c.autCongr σ⁻¹))⁻¹).val)ᵀ.det = _
  rw [Matrix.det_transpose, map_inv, map_inv, inv_inv, hdet]
  exact common_cyclo c away σ _ hF.2

theorem any_geometric_det {x : Pt}
    {r : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)}
    {V : WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ x.k x.P ℂ 2} {i : ℂ →+* PadicAlgCl ℓ}
    (iso : V.Iso (U.map i))
    (att : WeilDeligneTheory.IsAttachedWeilDeligne x.k x.P r V)
    {q : ℕ} (hd : ∀ (F : G), IsFrob x.k x.P F → (r F⁻¹).det = q) :
    ∀ (F : G) (hF : IsFrob x.k x.P F),
      (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)⁻¹).det = q := by
  obtain ⟨b,t,hb,_,e⟩ := att
  obtain ⟨X,_,f⟩ := iso
  intro F hF
  let w := (⟨F, Subgroup.subset_closure hF⟩ : x.W)⁻¹
  have hσ : (F * b)⁻¹ ∈ J x := (J x).inv_mem (by simpa using frob_ratio (x := x) hb hF)
  have hw : (w : G) = b ^ (1 : ℤ) * (F * b)⁻¹ := by
    change F⁻¹ = b ^ (1 : ℤ) * (F * b)⁻¹
    rw [zpow_one, _root_.mul_inv_rev, mul_inv_cancel_left]
  have hdet := congrArg Matrix.det (e 1 _ hσ w hw)
  change (r F⁻¹).det = _ at hdet
  rw [det_mul, exp_nil_det V.nil, mul_one, hd F hF] at hdet
  have hh := congrArg Matrix.det (f w)
  rw [det_mul, det_mul, ← hdet] at hh
  change _ = (i.mapMatrix (U.ρ w)).det * _ at hh
  apply i.injective
  rw [map_natCast, RingHom.map_det]
  exact mul_right_cancel₀ (Units.ne_zero X.det) (hh.symm.trans (mul_comm _ _))

theorem parameter_determinants (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2} (hU : IsRec (motivic π) v U) :
      (∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1) ∧
      ∀ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
        (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).det = Ideal.absNorm v.asIdeal := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  obtain ⟨ex, loc, _⟩ := h.2.2.2.1 k
  obtain ⟨ℓ, hℓ, away⟩ := prime_away v
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨ι⟩ := ex.complex ℓ
  obtain ⟨c⟩ := ex.closure
  obtain ⟨d,hd⟩ := (ex.form P).2.1
  let lam := ι.symm.toRingHom.comp P.E.subtype
  obtain ⟨n,t,ht⟩ := ((ex.part P d ℓ hd).2 lam).2
  have hrk := ((loc P π hP).2 ℓ lam c n d t ht).1.trans hp.1
  subst n
  have hl := ((loc P π hP).1 v).2
  obtain ⟨⟨V,hV⟩,_,e⟩ := hl.weilDeligne ℓ lam c 2 d t ht
  have iso := e ι.symm (fun _ => rfl) V U hV hU
  have att := (hV.resolve_right (fun h => away h.1)).2
  let T := cohomology c t.toMonoidHom
  have hm : (ptV k v).P.IsMaximal := (ptV k v).max
  have ho : (ptV k v).P.LiesOver v.asIdeal := ⟨(ptV k v).ov.symm⟩
  refine ⟨any_inertial_det (x := ptV k v) iso att ?_,
    any_geometric_det (x := ptV k v) iso att ?_⟩
  · intro w hw
    obtain ⟨u, hu, eu⟩ := matrixOf_inertia_lift T w.val hw
    refine (congrArg Matrix.det eu).trans ?_
    exact ESDeter.det_cohomology_inertia ESDeter.finite_chebotarev Frobenius.gln_frobenius
      (h.1.2 k).toCorrespondenceFinite h.2.2.1 hp (ESDeter.trivialCentral_of_isCC hp.2.1 hω)
      hP lam ht c away u hu
  · intro F hF
    have hh := ESDeter.det_eq_cyclo ESDeter.finite_chebotarev Frobenius.gln_frobenius
      (h.1.2 k).toCorrespondenceFinite h.2.2.1 hp (ESDeter.trivialCentral_of_isCC hp.2.1 hω)
      hP lam ht
    have haway : (ℓ : 𝓞 Qb) ∉ (ptV k v).P := by
      rw [← map_natCast (algebraMap (𝓞 k) (𝓞 Qb)), ← Ideal.mem_of_liesOver (ptV k v).P v.asIdeal]
      exact away
    have he := det_matrix_geometric hh c haway hF
    have hov : (ptV k v).P.under (𝓞 k) = v.asIdeal := (ptV k v).ov
    rw [hov] at he
    exact he

theorem matched_parameter (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π) :
    ∃ U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2, IsRec (motivic π) v U ∧
      (∀ w : (ptV k v).W, w.val ∈ J (ptV k v) → (U.ρ w).det = 1) ∧
      ∀ (F : G) (hF : IsFrob (ptV k v).k (ptV k v).P F),
        (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : (ptV k v).W)⁻¹).det = Ideal.absNorm v.asIdeal := by
  obtain ⟨U,hU,_⟩ := NumberFieldES.Conductor.any_parameter (v := v) hp hω hP
  exact ⟨U,hU,parameter_determinants hp hω hP hU⟩

/-- The common special fibre for any chosen local parameter suffices.
No choice of conjugacy representative is prescribed by the theorem. -/
theorem FixedFibre.comm_of_isRec [NumberField P.E] {D : Type} [DivisionRing D] [CharZero D]
    [Algebra P.E D] [FiniteDimensional ℚ D] [IsScalarTower ℚ P.E D]
    {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (h : FixedFibre P.E D (ptV k v) U) (hD : Module.finrank P.E D = 4)
    (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    (hU : IsRec (motivic π) v U) :
    ∀ u v, U.ρ u * U.ρ v = U.ρ v * U.ρ u := by
  obtain ⟨hd, hdet⟩ := parameter_determinants hp hω hP hU
  exact h.comm hD hd hdet

/-- At index two the required quaternion rank follows from the endomorphism lattice. -/
theorem FixedFibre.comm_at_two [NumberField P.E] {D : Type} [DivisionRing D] [CharZero D]
    [Algebra P.E D] {U : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ 2}
    (h : FixedFibre P.E D (ptV k v) U)
    (M : Lie.RationalModel P D) (idx : P.Index 2)
    (hp : ParallelTwo π) (hω : Trivial π) (hP : Belongs P π)
    (hU : IsRec (motivic π) v U) :
    ∀ u v, U.ρ u * U.ρ v = U.ρ v * U.ρ u := by
  have hD : Module.finrank P.E D = 4 := M.relative_rank idx
  let _ : FiniteDimensional P.E D := FiniteDimensional.of_finrank_pos (by omega)
  let _ : FiniteDimensional ℚ D := FiniteDimensional.trans ℚ P.E D
  exact h.comm_of_isRec hD hp hω hP hU

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.common_cyclo
#print axioms NumberFieldES.Ramification.det_matrix_geometric
#print axioms NumberFieldES.Ramification.any_geometric_det
#print axioms NumberFieldES.Ramification.matched_parameter
#print axioms NumberFieldES.Ramification.FixedFibre.comm_of_isRec
#print axioms NumberFieldES.Ramification.FixedFibre.comm_at_two