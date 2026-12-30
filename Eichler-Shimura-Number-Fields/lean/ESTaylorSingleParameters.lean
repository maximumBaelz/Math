import ESTaylorLevelSum
/-!
# One uniformizer per place

The Hecke operators at two uniformizers are sums over the very same
orbit. We first prove this equality for any number of diagonal entries.
For the test place we use only invariance of the constant term at
one uniformizer. In the nonzero case all the branch averages are nonzero
and hence their integrands are integrable.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter MeasureTheory
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric IsEigen HasLevel FiniteLevel generated)
open RamanujanSelberg (Sat G IsCuspForm HasInfinitesimalCharacter KO finitePlaceEmbedding
  blockScalarDiagonal hecke Unif q)
open scoped Classical InnerProductSpace
namespace NumberFieldES.Taylor
open NumberFieldES.Conductor
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {θ : Operators N → ℂ}
  {φ : G k 2 → ℂ}

open RamanujanSelberg (Ad Blk uni)
open IsDedekindDomain
theorem uniformizer_packet {v : Place k} {a b : (v.adicCompletion k)ˣ}
    (ha : Unif v a) (hb : Unif v b) (i : ℕ) :
    ∃ j ∈ KO v 2, blockScalarDiagonal i b = blockScalarDiagonal i a * j := by
  let r := a⁻¹ * b
  have hr : Valued.v r.val = 1 := by
    rw [show r = a⁻¹ * b from rfl,Units.val_mul,Units.val_inv_eq_inv_val]
    rw [map_mul,map_inv₀,show Valued.v b.val = Valued.v a.val from hb.trans ha.symm,
      inv_mul_cancel₀ ((map_ne_zero _).mpr a.ne_zero)]
  have hu : r ∈ (v.adicCompletionIntegers k).units :=
    HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr hr
  let t : (v.adicCompletionIntegers k)ˣ :=
    ⟨⟨r.val,hu.1⟩,⟨r.inv,hu.2⟩,Subtype.ext r.val_inv,Subtype.ext r.inv_val⟩
  refine ⟨blockScalarDiagonal i r,?_,?_⟩
  · refine ⟨blockScalarDiagonal i t,?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro m n
    by_cases h : m = n
    · subst n
      simp only [blockScalarDiagonal,Matrix.diagonal_apply_eq,Matrix.GeneralLinearGroup.map_apply]
      split
      · rfl
      · exact map_one _
    · simp [blockScalarDiagonal,Matrix.diagonal_apply_ne _ h]
  · apply Units.ext
    rw [Units.val_mul]
    simp only [blockScalarDiagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext m
    split
    · exact congrArg Units.val (show b = a * r by simp [r])
    · exact (one_mul _).symm

theorem hecke_uniformizer {v : Place k} {a b : (v.adicCompletion k)ˣ}
    (ha : Unif v a) (hb : Unif v b) (i : ℕ) :
    hecke v (blockScalarDiagonal i b) φ = hecke v (blockScalarDiagonal i a) φ := by
  obtain ⟨j,hj,h⟩ := uniformizer_packet ha hb i
  rw [h]
  funext g
  unfold hecke
  rw [QuotientGroup.mk_mul_of_mem _ hj]

private theorem orbit_invariant_single {A H : Type} [Group H] [Group A] (K : Subgroup H)
    (e : H →* A) (f : A → ℂ) (t : H)
    (hK : ∀ a ∈ K, ∀ g, f (g * e a) = f g)
    (ht : ∀ g, f (g * e t) = f g)
    (c : H ⧸ K) (hc : c ∈ MulAction.orbit K (t : H ⧸ K)) (g : A) :
    f (g * e c.out) = f g := by
  obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hc
  change f (g * e (QuotientGroup.mk (a.val*t) : H ⧸ K).out) = f g
  obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul K (a.val*t)
  rw [hb,map_mul,← mul_assoc,hK _ b.property,map_mul,← mul_assoc,ht,hK _ a.property]

/-- The principal diagonal identity and right invariance imply the same
identity on each branch. The integral of the Hecke sum gives the degree
factor even when the test eigenvalue is zero. -/
theorem constant_zero_single {v : Place k} (hd : PrimeDegree v) {z : ℂ}
    (he : ∀ ϖ, Unif v ϖ → ∀ g, hecke v (blockScalarDiagonal 1 ϖ) φ g = z * φ g)
    (hn : z ≠ 1 + (Ideal.absNorm v.asIdeal : ℂ))
    (hk : ∀ a ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v a) = φ g)
    {μ : Measure (Unipotent k)} {E : Set (Unipotent k)}
    {a : (v.adicCompletion k)ˣ} (ha : Unif v a)
    (ht : ∀ g, ct φ μ E (g * finitePlaceEmbedding v (blockScalarDiagonal 1 a)) = ct φ μ E g)
    (g : G k 2) : ct φ μ E g = 0 := by
  obtain ⟨ϖ,hu,hfin,hcard⟩ := hd
  have hk' (a) (ha : a ∈ KO v 2) (j : G k 2) :
      ct φ μ E (j * finitePlaceEmbedding v a) = ct φ μ E j := by
    simp only [ct,← mul_assoc,hk a ha]
  have hsame (j : G k 2) :
      ct φ μ E (j * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) = ct φ μ E j := by
    obtain ⟨d,hk₀,h⟩ := uniformizer_packet ha hu 1
    rw [h,map_mul,← mul_assoc,hk' d hk₀,ht]
  let S := PrimeOrbit v ϖ
  let _ : Fintype S := hfin.fintype
  let b := fun c : S => finitePlaceEmbedding v c.val.out
  have hb (c : S) : ct φ μ E (g * b c) = ct φ μ E g :=
    orbit_invariant_single _ _ (ct φ μ E) _ hk' hsame _ c.property g
  have hsum (x : Unipotent k) :
      z * φ (uni x * g) = ∑ c : S, φ (uni x * (g * b c)) := by
    rw [← he ϖ hu,hecke,← finsum_set_coe_eq_finsum_mem,finsum_eq_sum_of_fintype]
    simp only [b,mul_assoc]
    rfl
  by_contra h
  have hI (c : S) (_ : c ∈ Finset.univ) :
      Integrable (fun x : Unipotent k => φ (uni x * (g * b c))) (μ.restrict E) :=
    Integrable.of_integral_ne_zero (show ct φ μ E (g * b c) ≠ 0 by rw [hb]; exact h)
  have heq : z * ct φ μ E g = (1 + (Ideal.absNorm v.asIdeal : ℂ)) * ct φ μ E g := calc
    _ = ∫ x in E, z * φ (uni x * g) ∂μ := (integral_const_mul z _).symm
    _ = ∫ x in E, ∑ c : S, φ (uni x * (g * b c)) ∂μ := by simp_rw [hsum]
    _ = ∑ c : S, ct φ μ E (g * b c) := integral_finsetSum _ hI
    _ = _ := by
      have hc : Fintype.card S = 1 + Ideal.absNorm v.asIdeal :=
        Nat.card_eq_fintype_card.symm.trans hcard
      simp only [hb,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact hn (mul_right_cancel₀ h heq)

variable {p : Good N} {w : 𝓞 k}

/-- One local generator may be chosen independently for each coefficient.
Only the constant term at the test place enters the criterion. -/
structure ScalarAt (p : Good N) (φ : G k 2 → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) k) g,
    φ (Matrix.GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = φ g
  cen : ∀ z : (Ad k)ˣ, ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal 2 z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  finite : FiniteLevel φ
  level : ∀ v : Place k, HasLevel v (multiplicity v.asIdeal N) φ
  infinity : ∀ τ : k →+* ℂ, HasInfinitesimalCharacter τ φ infinityTwo
  constant : ∃ a, Unif p.val a ∧
    ∀ (μ : Measure (Unipotent k)) [μ.IsAddHaarMeasure] E, Cell μ E →
    ∀ g, ct φ μ E (g * finitePlaceEmbedding p.val (blockScalarDiagonal 1 a)) = ct φ μ E g

theorem ScalarAt.cusp (h : ScalarAt p φ) (hφ : φ ≠ 0)
    (hw : RayGenerator p w) {z s : ℂ}
    (ht : ∀ ϖ, Unif p.val ϖ → ∀ g, hecke p.val (blockScalarDiagonal 1 ϖ) φ g = z * φ g)
    (hs : ∀ ϖ, Unif p.val ϖ → ∀ g, hecke p.val (blockScalarDiagonal 2 ϖ) φ g = s * φ g)
    (hn : z ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    IsCuspForm φ := by
  have hl := h.level p.val
  rw [multiplicity_eq_zero_of_not_dvd p.property] at hl
  obtain ⟨a,ha,_⟩ := sat_of_generators p.val hl _ _ ht hs
  refine ⟨h.cont,h.inv,h.cen,h.bdd,?_,hφ⟩
  intro i hi hi'
  have hi1 : i = 1 := by omega
  subst i
  intro μ inst E hE g
  obtain ⟨a,hu,hct⟩ := h.constant
  exact constant_zero_single hw.prime_degree ht hn ha.2.1 hu (hct μ E hE) g

variable {Z D A B Z₁ Z₀ V : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  [CompleteSpace Z] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup Z₁] [Module ℂ Z₁] [AddCommGroup Z₀] [Module ℂ Z₀]
  [AddCommGroup V] [Module ℂ V] {U : B → Subgroup (𝓞 k)ˣ}
  [∀ b, (U b).FiniteIndex] {T : Ends.ComplexMap U Z₁ Z₀}
  {S : Module.End ℂ Z₁}



/-- On least-norm representatives a scalar frame separates vectors. The
regularity assumptions are imposed only on nonzero coefficients. Each
operator identity need be checked at a single local generator. -/
structure ScalarFrame (p : Good N) (P : PeriodTests N Z D) (A : Type) where
  coeff : A → Z →ₗ[ℂ] (G k 2 → ℂ)
  separate : ∀ y ∈ P.invisibleᗮ, (∀ i, coeff i y = 0) → y = 0
  laws : ∀ i, ∀ y ∈ P.invisibleᗮ, coeff i y ≠ 0 → ScalarAt p (coeff i y)
  branches : ∀ i, ∀ y ∈ P.invisibleᗮ, coeff i y ≠ 0 → ∀ v : Good N,
    ∃ a, Unif v.val a ∧ ∀ g,
      hecke v.val (blockScalarDiagonal 1 a) (coeff i y) g = coeff i (P.hecke (.inl v) y) g ∧
      hecke v.val (blockScalarDiagonal 2 a) (coeff i y) g = coeff i (P.hecke (.inr v) y) g

theorem CoefficientModel.scalarFrame {P : PeriodTests N Z D}
    (M : CoefficientModel P.forms A) (hw : RayGenerator p w) :
    Nonempty (ScalarFrame p P A) := by
  refine ⟨⟨M.coeff,M.separate,?_,?_⟩⟩
  · intro i y hy _
    have h := M.laws i y hy
    obtain ⟨a,ha,_⟩ := hw.prime_degree
    exact ⟨h.cont,h.inv,h.cen,h.bdd,h.finite,h.level,h.infinity,a,ha,
      fun μ _ E hE => (h.constant μ E hE).2 p hw.ray_one a ha⟩
  intro i y hy _ v
  let b := (v.val.valuation_exists_uniformizer k).choose
  let a : (v.val.adicCompletion k)ˣ :=
    Units.mk0 (kv v.val b) ((map_ne_zero _).mpr (v.val.valuation_uniformizer_ne_zero k))
  have ha : Unif v.val a := by
    change Valued.v (kv v.val b) = _
    rw [show Valued.v (kv v.val b) = v.val.valuation k b from
      v.val.valuedAdicCompletion_eq_valuation' b]
    exact (v.val.valuation_exists_uniformizer k).choose_spec
  exact ⟨a,ha,fun g => ⟨M.T i y hy v a ha g,M.S i y hy v a ha g⟩⟩

open CategoryTheory AlgebraicGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open ReciprocityAllWeights.EtaleCohomologyOfVarieties
open MainClauses.ArithmeticGeometry
open NumberField Module Polynomial
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems



theorem taylor_from_single_parameters (hw : RayGenerator p w)
    (P : PeriodTests N Z D)
    (E : Ends.Coordinates T p V)
    (hi : ∀ z x, ∀ u ∈ U₁ N, E.view z (Ends.rightWindow x u) = E.view z x)
    (hsum : ∀ z x, E.view (S z) x =
      ∑ᶠ q ∈ hw.levelOrbit, E.view z (Ends.rightWindow x q.out))
    (R : T.Realization P.forms.comparison)
    (hs : ∀ z, R.ordinary (T.classes (S z)) =
      (P.transpose (.inl p)).dualMap (R.ordinary (T.classes z)))
    (M : ScalarFrame p P A) {x : Module.Dual ℂ D} (hx : x ≠ 0)
    (he : ∀ i, (P.transpose i).dualMap x = θ i • x)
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
  obtain ⟨c,hc⟩ := Ends.compact_lift_of_level_sum R E hw hi hsum hs (x := x) (he (.inl p)) hn
  obtain ⟨y,hy,hyx,hθ⟩ := P.forms.simultaneous_lift P.relations.adjoint he (z := c.val) hc
  have hy0 : y ≠ 0 := fun h => hx (by rw [← hyx,h,map_zero])
  obtain ⟨i,hne⟩ := not_forall.mp (mt (M.separate y hy) hy0)
  change ∀ j, P.hecke j y = θ j • y at hθ
  have ht (v : Good N) (ϖ) (hu : Unif v.val ϖ) (g : G k 2) :
      hecke v.val (blockScalarDiagonal 1 ϖ) (M.coeff i y) g = θ (.inl v) * M.coeff i y g := by
    obtain ⟨a,ha,heq⟩ := M.branches i y hy hne v
    rw [hecke_uniformizer ha hu, (heq g).1,hθ,map_smul,Pi.smul_apply,smul_eq_mul]
  have hs' (v : Good N) (ϖ) (hu : Unif v.val ϖ) (g : G k 2) :
      hecke v.val (blockScalarDiagonal 2 ϖ) (M.coeff i y) g = θ (.inr v) * M.coeff i y g := by
    obtain ⟨a,ha,heq⟩ := M.branches i y hy hne v
    rw [hecke_uniformizer ha hu, (heq g).2,hθ,map_smul,Pi.smul_apply,smul_eq_mul]
  have h := M.laws i y hy hne
  have hφ := h.cusp hne hw (ht p) (hs' p) hn
  obtain ⟨σ,hσ⟩ := cusp_of_adelic (θ := θ) (level_ne_zero p) hφ h.finite h.level h.infinity ht hs'
  exact ⟨σ,hσ,hσ.geometric_data (level_ne_zero p)⟩

end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.hecke_uniformizer
#print axioms NumberFieldES.Taylor.constant_zero_single
#print axioms NumberFieldES.Taylor.CoefficientModel.scalarFrame
#print axioms NumberFieldES.Taylor.taylor_from_single_parameters

