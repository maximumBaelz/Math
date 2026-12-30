import ArbitraryES
/-!
# Taylor's ordinary cohomology criterion

A proof of the arithmetic, group-cohomological and spectral implications of
the comparison data in Lemma 6. The classical comparison itself is an input.
In particular this module does not construct Y₁(N), its compactification or
its harmonic automorphic decomposition.

* Boundary supplies the restriction coordinates on the unit-cohomology
  groups and the maps of the individual branches on top exterior powers.
* Comparison and Spectrum give the Hecke-equivariant maps, the pairing
  against compact tests and the finite spectral decomposition.
* ResidualAt specifies the determinant action on the residual part.
* CuspData supplies the weight, central action and local newvector comparison
  for each summand. None of these inputs selects a summand for a given θ.

The implication from the comparison data to occurrence of the same simultaneous
eigencharacter is proved in realize, then specialized in taylor_cusp.
-/
noncomputable section
set_option autoImplicit false
open NumberField
open MainClauses.AbelianCuspForms hiding Rep
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace NumberFieldES.Taylor

section Arithmetic
variable {K : Type} [Field K] [NumberField K]

/-- A totally positive element has nonnegative norm. Group the embeddings
by place: the real factors are positive and conjugate pairs contribute
squares of absolute values. -/
theorem norm_nonneg_of_totally_positive {x : K} (hp : ∀ f : K →+* ℝ, 0 < f x) :
    0 ≤ Algebra.norm ℚ x := by
  apply abs_eq_self.mp
  apply Rat.cast_injective (α := ℂ)
  rw [← Complex.ofReal_ratCast, ← InfinitePlace.prod_eq_abs_norm, Complex.ofReal_prod,
      ← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x, ← Fintype.prod_equiv
        (RingHom.equivRatAlgHom K ℂ) (fun f => f x) (fun φ => φ x)
        (fun _ => by simp [RingHom.equivRatAlgHom_apply]),
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => φ x)]
  apply Finset.prod_congr rfl
  intro w _
  have he : (Finset.univ.filter (fun φ => InfinitePlace.mk φ = w)) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← InfinitePlace.mk_embedding w, InfinitePlace.mk_eq_iff,
        InfinitePlace.mk_embedding, ComplexEmbedding.conjugate, star_involutive.eq_iff]
  rw [he]
  by_cases hr : w.IsReal
  · rw [InfinitePlace.conjugate_embedding_eq_of_isReal hr, Finset.insert_eq_of_mem
        (Finset.mem_singleton_self _), Finset.prod_singleton, hr.mult_eq_one, pow_one,
        ← InfinitePlace.embedding_of_isReal_apply hr,
        ← InfinitePlace.norm_embedding_of_isReal hr, Real.norm_eq_abs, abs_of_pos (hp _)]
  · have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := by
      rwa [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← InfinitePlace.isReal_iff]
    rw [Finset.prod_pair hne, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj',
        (InfinitePlace.not_isReal_iff_isComplex.mp hr).mult_eq_two, Complex.ofReal_pow,
        InfinitePlace.norm_embedding_eq]

theorem norm_pos_of_totally_positive {x : K} (hx : x ≠ 0)
    (hp : ∀ f : K →+* ℝ, 0 < f x) : 0 < Algebra.norm ℚ x :=
  lt_of_le_of_ne (norm_nonneg_of_totally_positive hp) (Algebra.norm_ne_zero_iff.mpr hx).symm

/-- The complex absolute values here run over embeddings, so a complex place
counts twice. -/
theorem prod_unit (u : (𝓞 K)ˣ) :
    ∏ σ : K →+* ℂ, ‖σ (u : K)‖ = 1 := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ => ‖σ (u : K)‖)
      (fun φ => ‖φ (u : K)‖) (fun _ => by simp [RingHom.equivRatAlgHom_apply]),
      ← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast,
      ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, ← Rat.cast_abs,
      NumberField.Units.norm, Rat.cast_one]

/-- A shortcut in degree [K:ℚ]. The missing embeddings cannot cover all
infinite places. At an omitted place choose a Dirichlet unit contracting at
every other place. A positive power lies in the prescribed finite-index
subgroup. Its product over the missing embeddings cannot have absolute
value one unless the set of missing embeddings is empty. -/
theorem top_weight (U : Subgroup (𝓞 K)ˣ) [U.FiniteIndex]
    (S : Finset (K →+* ℂ)) (j : ℕ)
    (hdeg : S.card + j = Module.finrank ℚ K) (hj : j ≤ NumberField.Units.rank K)
    (hχ : ∀ v ∈ U, ∏ σ ∈ S, σ (v : K) = 1) :
    S = Finset.univ := by
  have hc : Sᶜ.card = j := by rw [Finset.card_compl, Embeddings.card]; omega
  have hlt : (Sᶜ.image InfinitePlace.mk).card < (Finset.univ : Finset (InfinitePlace K)).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    rw [hc, Finset.card_univ]
    unfold NumberField.Units.rank at hj
    have hp := Fintype.card_pos (α := InfinitePlace K)
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨u, hu⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K w
  let v := u ^ U.index
  have hv : v ∈ U := U.pow_index_mem u
  have h1 := congrArg (fun z : ℂ => ‖z‖) (hχ v hv)
  change ‖∏ σ ∈ S, σ (v : K)‖ = ‖(1 : ℂ)‖ at h1
  rw [norm_prod, norm_one] at h1
  have hall := S.prod_mul_prod_compl (fun σ => ‖σ (v : K)‖)
  rw [prod_unit, h1, one_mul] at hall
  by_contra hs
  have hne := Finset.nonempty_iff_ne_empty.mpr (mt (Finset.compl_eq_empty_iff S).mp hs)
  have hsmall : (∏ σ ∈ Sᶜ, ‖σ (v : K)‖) < ∏ _σ ∈ Sᶜ, (1 : ℝ) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun σ _ =>
      NumberField.Units.pos_at_place v (InfinitePlace.mk σ)) ?_ hne
    intro σ hσ
    have he : InfinitePlace.mk σ ≠ w := fun he => hw (Finset.mem_image.mpr ⟨σ,hσ,he⟩)
    have hx := (Real.log_neg_iff (NumberField.Units.pos_at_place u _)).mp (hu _ he)
    dsimp only [v]
    rw [NumberField.Units.coe_pow, map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (Subgroup.FiniteIndex.index_ne_zero (H := U))
  rw [hall, Finset.prod_const_one] at hsmall
  exact lt_irrefl _ hsmall

omit [NumberField K] in
/-- The two triangular representatives act on the unipotent radical by
the *inverse* diagonal ratio when the rational correction is on the left.
The equality avoids computing a matrix inverse. -/
theorem triangular_correction (a b z x : K) (ha : a ≠ 0) :
    !![1, x; 0, 1] * !![a, z; 0, b] =
      !![a, z; 0, b] * !![1, (b / a) * x; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- Determinant of multiplication, computed in a rational basis. -/
theorem left_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ K) (x : K) :
    ((Algebra.leftMulMatrix b) x).det = Algebra.norm ℚ x :=
  (Algebra.norm_eq_matrix_det b x).symm

/-- For the totally positive generator the orientation is positive.
The sign follows separately from norm_pos_of_totally_positive. -/
theorem principal_norm (w : 𝓞 K) (hpos : 0 < Algebra.norm ℚ (w : K)) :
    Algebra.norm ℚ (w : K) = (Ideal.absNorm (Ideal.span {w}) : ℚ) := by
  rw [← abs_of_pos hpos, ← Algebra.coe_norm_int, Ideal.absNorm_span_singleton,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Sum of the branch determinants on top exterior degree. -/
def branchTrace (x : K) (q : ℕ) : ℂ :=
  (∑ _ : Fin q, ((Algebra.norm ℚ x⁻¹ : ℚ) : ℂ)) + ((Algebra.norm ℚ x : ℚ) : ℂ)

theorem branchTrace_eq (w : 𝓞 K) (hpos : 0 < Algebra.norm ℚ (w : K))
    (q : ℕ) (hq : q = Ideal.absNorm (Ideal.span {w})) :
    branchTrace (w : K) q = 1 + (q : ℂ) := by
  have hn := (principal_norm w hpos).trans (congrArg (Nat.cast : ℕ → ℚ) hq.symm)
  have h₀ : (w : K) ≠ 0 := by
    intro hw
    rw [hw, Algebra.norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hm : (q : ℚ) * Algebra.norm ℚ (w : K)⁻¹ = 1 := by
    rw [← hn, ← map_mul, mul_inv_cancel₀ h₀, map_one]
  have hm' : (q : ℂ) * ((Algebra.norm ℚ (w : K)⁻¹ : ℚ) : ℂ) = 1 := by exact_mod_cast hm
  simp [branchTrace, hn, hm']

end Arithmetic

section GroupCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {G : Type} [CommGroup G]

/-- A natural endomorphism vanishing on the trivial representation and
equal to the identity on a coefficient module of scalar character z at g. -/
def centralEnd (g : G) (z : ℂ) (A : Rep.{0} ℂ G) : A ⟶ A :=
  (z - 1)⁻¹ • (A.applyAsHom g - 𝟙 A)

theorem centralEnd_comm (g : G) (z : ℂ) {A B : Rep.{0} ℂ G} (f : A ⟶ B) :
    centralEnd g z A ≫ f = f ≫ centralEnd g z B := by
  unfold centralEnd
  rw [Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp, Preadditive.comp_sub,
      Rep.applyAsHom_comm, Category.id_comp, Category.comp_id]

theorem centralEnd_trivial (g : G) (z : ℂ) :
    centralEnd g z (Rep.trivial ℂ G ℂ) = 0 := by
  have h : (Rep.trivial ℂ G ℂ).applyAsHom g = 𝟙 _ := by ext; rfl
  rw [centralEnd, h, sub_self, smul_zero]

theorem centralEnd_scalar {A : Rep.{0} ℂ G} (g : G) {z : ℂ} (hz : z ≠ 1)
    (h : ∀ x : A, A.ρ g x = z • x) : centralEnd g z A = 𝟙 A := by
  have hg : A.applyAsHom g = z • 𝟙 A := by ext x; exact h x
  have he : z • 𝟙 A - 𝟙 A = (z - 1) • 𝟙 A := by rw [sub_smul, one_smul]
  rw [centralEnd, hg, he, inv_smul_smul₀ (sub_ne_zero.mpr hz)]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nontrivial scalar action annihilates group cohomology in every
degree. Apply the central operation to a projective resolution. It lifts
zero, hence is null-homotopic. On Hom into the coefficient representation
it induces the identity. -/
theorem vanishing {A : Rep.{0} ℂ G} (g : G) {z : ℂ} (hz : z ≠ 1)
    (h : ∀ x : A, A.ρ g x = z • x) (n : ℕ) :
    IsZero (groupCohomology A n) := by
  let P := Rep.barResolution ℂ G
  let T : P.complex ⟶ P.complex :=
    { f := fun i => centralEnd g z (P.complex.X i)
      comm' := fun i j _ => centralEnd_comm g z (P.complex.d i j) }
  have ht : T ≫ P.π = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    cases i with
    | zero =>
      change centralEnd g z _ ≫ (P.π.f 0 : _ ⟶ Rep.trivial ℂ G ℂ) = 0
      rw [centralEnd_comm]
      have h0 : centralEnd g z
          (((ChainComplex.single₀ (Rep.{0} ℂ G)).obj (Rep.trivial ℂ G ℂ)).X 0) = 0 :=
        centralEnd_trivial g z
      rw [h0, comp_zero]
    | succ i =>
      rw [HomologicalComplex.comp_f, P.π_f_succ, comp_zero, HomologicalComplex.zero_f]
  let F := ((linearYoneda ℂ (Rep.{0} ℂ G)).obj A).rightOp
  have hh := (F.mapHomotopy (ProjectiveResolution.liftHomotopyZero
    (P := P) (Q := P) T ht)).unop
  let U := unopFunctor (ModuleCat ℂ) (ComplexShape.down ℕ)
  let D := F.mapHomologicalComplex (ComplexShape.down ℕ)
  have h1 : U.map (D.map T).op = 𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change centralEnd g z (P.complex.X i) ≫ (f : P.complex.X i ⟶ A) = f
    rw [centralEnd_comm, centralEnd_scalar g hz h, Category.comp_id]
  have h0 : U.map (D.map (0 : P.complex ⟶ P.complex)).op = 0 := by simp
  change Homotopy (U.map (D.map T).op)
    (U.map (D.map (0 : P.complex ⟶ P.complex)).op) at hh
  rw [h1,h0] at hh
  apply IsZero.of_iso _ (groupCohomologyIso A n P)
  rw [IsZero.iff_id_eq_zero]
  have e := hh.homologyMap_eq n
  rw [homologyMap_id, homologyMap_zero] at e
  exact e

theorem scalar_of_cohomology {A : Rep.{0} ℂ G} (g : G) (z : ℂ)
    (h : ∀ x : A, A.ρ g x = z • x) {n : ℕ} {x : groupCohomology A n}
    (hx : x ≠ 0) : z = 1 := by
  by_contra hz
  have he := (IsZero.iff_id_eq_zero _).mp (vanishing g hz h n)
  exact hx (congrArg (fun f : groupCohomology A n ⟶ groupCohomology A n => f.hom x) he)

end GroupCohomology

section Spectrum
variable {I J H C L V R D : Type}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup R] [Module ℂ R]

/-- Three cohomology spaces (ordinary H, compact C, harmonic L). The two
pairings encode the classical comparison with compact test forms D, including
orientation coefficients when necessary. No lift of an eigenvector is assumed. -/
structure Comparison (I H C L D : Type)
    [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
    [AddCommGroup L] [Module ℂ L] where
  ordinary : I → Module.End ℂ H
  compact : I → Module.End ℂ C
  harmonic : I → Module.End ℂ L
  forget : C →ₗ[ℂ] H
  project : C →ₗ[ℂ] L
  forget_map : ∀ i c, forget (compact i c) = ordinary i (forget c)
  project_map : ∀ i c, project (compact i c) = harmonic i (project c)
  pairing : H → D → ℂ
  test : D → L →ₗ[ℂ] ℂ
  duality : ∀ x, (∀ d, pairing x d = 0) → x = 0
  integration : ∀ c d, pairing (forget c) d = test d (project c)

theorem Comparison.kernel (A : Comparison I H C L D) {c : C}
    (h : A.project c = 0) : A.forget c = 0 := by
  apply A.duality
  intro d
  rw [A.integration, h, map_zero]

/-- Harmonic spectral coordinates. We use only separation, diagonal action
at good places and stability of the cuspidal subspace. -/
structure Spectrum (A : Comparison I H C L D) (J V R : Type)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
    (a : J → I → ℂ) where
  res : L →ₗ[ℂ] R
  cusp : J → L →ₗ[ℂ] V
  separate : ∀ y, res y = 0 → (∀ j, cusp j y = 0) → y = 0
  stable : ∀ i y, res y = 0 → res (A.harmonic i y) = 0
  cusp_eval : ∀ i j y, cusp j (A.harmonic i y) = a j i • cusp j y

/-- Subtracting an eigenvalue from a Hecke operator preserves the chosen
ordinary character and keeps its image nonzero if the two values differ. -/
theorem subtract_preserves (A : Comparison I H C L D) (θ : I → ℂ) (i : I)
    (b : ℂ) (hb : θ i ≠ b) {c : C} (hn : A.forget c ≠ 0)
    (he : ∀ u, A.ordinary u (A.forget c) = θ u • A.forget c) :
    A.forget (A.compact i c - b • c) ≠ 0 ∧
      ∀ u, A.ordinary u (A.forget (A.compact i c - b • c)) =
            θ u • A.forget (A.compact i c - b • c) := by
  rw [map_sub, A.forget_map, he i, map_smul, ← sub_smul]
  refine ⟨smul_ne_zero (sub_ne_zero.mpr hb) hn, ?_⟩
  intro u
  rw [map_smul, he u, smul_comm]

/-- Finite elimination through the subquotient. First clear the residual
part. If none of the finitely many cuspidal characters agrees everywhere
with θ, kill each remaining coordinate at one place where it differs.
This needs neither a Hecke-equivariant splitting nor semisimplicity on C. -/
theorem cusp_transfer [Fintype J] (A : Comparison I H C L D) (θ : I → ℂ)
    (a : J → I → ℂ) (i₀ : I) (r : ℂ) (S : Spectrum A J V R a)
    (res_eval : ∀ y, S.res (A.harmonic i₀ y) = r • S.res y)
    (hne : θ i₀ ≠ r) {c : C} (hn : A.forget c ≠ 0)
    (he : ∀ u, A.ordinary u (A.forget c) = θ u • A.forget c) :
    ∃ j, ∀ i, θ i = a j i := by
  by_contra! h
  have step (s : Finset J) :
      ∃ z, A.forget z ≠ 0 ∧
        (∀ u, A.ordinary u (A.forget z) = θ u • A.forget z) ∧
        S.res (A.project z) = 0 ∧
        (∀ j ∈ s, S.cusp j (A.project z) = 0) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨hn', he'⟩ := subtract_preserves A θ i₀ r hne hn he
      refine ⟨_, hn', he', ?_, by simp⟩
      rw [map_sub, A.project_map, map_smul, map_sub, res_eval, map_smul, sub_self]
    | @insert j s _ ih =>
      obtain ⟨z, hz, hθ, hr, hs⟩ := ih
      obtain ⟨i, hi⟩ := h j
      obtain ⟨hn', he'⟩ := subtract_preserves A θ i (a j i) hi hz hθ
      refine ⟨_, hn', he', ?_, ?_⟩
      · rw [map_sub, A.project_map, map_smul, map_sub, S.stable i _ hr, map_smul, hr,
          smul_zero, sub_zero]
      · intro k hk
        rw [map_sub, A.project_map, map_smul, map_sub, S.cusp_eval, map_smul]
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact sub_self _
        · rw [hs k hks, smul_zero, smul_zero, sub_zero]
  obtain ⟨z, hz, _, hr, hs⟩ := step Finset.univ
  exact hz (A.kernel (S.separate _ hr fun j => hs j (Finset.mem_univ _)))

end Spectrum

section Boundary
variable {K I H C L D B : Type} [Field K] [NumberField K]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup L] [Module ℂ L]

/-- Classical boundary input in total degree [K:ℚ]. The maps are weight
coordinates for restriction. Restriction vanishing everywhere gives a
compactly supported lift. The last hypothesis gives the individual
unipotent branch scalars in top degree, before summation and normalization. -/
structure Boundary (A : Comparison I H C L D) (B : Type)
    (i₀ : I) (w : 𝓞 K) (q : ℕ) where
  units : B → Subgroup (𝓞 K)ˣ
  finiteIndex : ∀ b, (units b).FiniteIndex
  weight : B → Finset (K →+* ℂ)
  unitDegree : B → ℕ
  total : ∀ b, (weight b).card + unitDegree b = Module.finrank ℚ K
  unitBound : ∀ b, unitDegree b ≤ NumberField.Units.rank K
  coeff : ∀ b, Rep.{0} ℂ (units b)
  action : ∀ b (u : units b) (y : coeff b),
      (coeff b).ρ u y = (∏ σ ∈ weight b, σ (u.val : K)) • y
  coord : ∀ b, H →ₗ[ℂ] groupCohomology (coeff b) (unitDegree b)
  exactness : ∀ x, (∀ b, coord b x = 0) → ∃ c, A.forget c = x
  branches : ∀ b, weight b = Finset.univ → ∀ x,
    coord b (A.ordinary i₀ x) =
      (∑ _ : Fin q,
        ((((Algebra.leftMulMatrix (Module.finBasis ℚ K)) (1 / (w : K))).det : ℚ) : ℂ) •
          coord b x) +
        ((((Algebra.leftMulMatrix (Module.finBasis ℚ K)) ((w : K) / 1)).det : ℚ) : ℂ) •
          coord b x

/-- A nontrivial ordinary eigenclass has zero boundary. -/
theorem boundary_zero {A : Comparison I H C L D} {i₀ : I} {w : 𝓞 K} {q : ℕ}
    (G : Boundary A B i₀ w q) (hp : 0 < Algebra.norm ℚ (w : K))
    (hq : q = Ideal.absNorm (Ideal.span {w})) {x : H} {t : ℂ}
    (hx : A.ordinary i₀ x = t • x) (hn : t ≠ 1 + (q : ℂ)) (b : B) :
    G.coord b x = 0 := by
  by_contra h
  let _ := G.finiteIndex b
  have ht : G.weight b = Finset.univ := by
    apply top_weight (G.units b) (G.weight b) (G.unitDegree b) (G.total b) (G.unitBound b)
    intro u hu
    exact scalar_of_cohomology (⟨u,hu⟩ : G.units b) _ (G.action b _) h
  have he := G.branches b ht x
  simp only [left_det, one_div, div_one] at he
  rw [hx, map_smul, ← Finset.sum_smul, ← add_smul] at he
  apply hn
  exact (smul_left_injective ℂ h he).trans (branchTrace_eq w hp q hq)

/-- Classical diagrams imply the cuspidal occurrence of any character
failing Taylor's principal-prime test. -/
theorem realize {J V R : Type} [Fintype J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
    {A : Comparison I H C L D} {i₀ : I} {w : 𝓞 K} {q : ℕ}
    (G : Boundary A B i₀ w q) (hp : 0 < Algebra.norm ℚ (w : K))
    (hq : q = Ideal.absNorm (Ideal.span {w})) {θ : I → ℂ} {x : H}
    (hx : x ≠ 0) (he : ∀ i, A.ordinary i x = θ i • x) (hn : θ i₀ ≠ 1 + (q : ℂ))
    {a : J → I → ℂ} (S : Spectrum A J V R a)
    (res_eval : ∀ y, S.res (A.harmonic i₀ y) = (1 + (q : ℂ)) • S.res y) :
    ∃ j, ∀ i, θ i = a j i := by
  obtain ⟨c, hc⟩ := G.exactness x (boundary_zero G hp hq (he i₀) hn)
  apply cusp_transfer A θ a i₀ _ S res_eval hn (c := c)
  · exact hc ▸ hx
  · rw [hc]
    exact he

end Boundary

open AutomorphicRepresentationsGL

section Archimedean
/-- Explicit calculation of minus rho for GL₂. -/
theorem neg_rho_two (n : ℕ) (hn : n = 2) :
    (Finset.univ : Finset (Fin n)).val.map (fun i => -((0 : ℂ) + rhoB n i)) =
      ((1 / 2 : ℂ) ::ₘ (-1 / 2 : ℂ) ::ₘ (0 : Multiset ℂ)) := by
  subst n
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    fin_cases i <;> simp
  rw [h]
  change (0 ::ₘ 1 ::ₘ (0 : Multiset (Fin 2))).map _ = _
  norm_num [rhoB]
  exact Multiset.cons_swap _ _ _

variable {k : Fld} [NumberField k]

/-- Conversion from the gln highest-weight convention (trivial coefficient
system) to the two unitary archimedean exponents. -/
theorem parallel_of_trivial {π : CF k} (hr : π.rk = 2) (hc : Cen π.f.1 0)
    (hw : π.f.Wt (fun _ _ => 0)) : ParallelTwo π := by
  refine ⟨hr, ⟨0, rfl, hc⟩, ?_⟩
  intro τ
  rw [(hw τ).2]
  simp only [Int.cast_zero]
  exact neg_rho_two _ hr

end Archimedean

section Local
variable {k : Fld} [NumberField k]

/-- Last row congruent to the last row of the identity modulo v^m.
The local norm convention is |uniformizer| = 1/q_v. -/
def LocalVector (π : CF k) (v : Place k) (m : ℕ) : Prop :=
  ∃ y : (π.f.loc v).Y, y ≠ 0 ∧ ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin π.rk),
    (∀ a b : Fin π.rk, a.val + 1 = π.rk →
      ‖(g.val - 1) a b‖ ≤ (RamanujanSelberg.q v)⁻¹ ^ m) →
        (π.f.loc v).π g y = y

/-- Casselman newvector comparison for the local representation,
including conductor compatibility with local Langlands. -/
def Newvectors (π : CF k) : Prop :=
  ∀ v, ∃ a, FormExponent π v a ∧ IsLeast {m | LocalVector π v m} a

/-- The local level bound follows from existence of a fixed vector and
minimality. The exponent is intrinsic to the gln local parameter. -/
theorem conductor_le {π : CF k} (hn : Newvectors π) (N : Place k → ℕ)
    (hv : ∀ v, LocalVector π v (N v)) (v : Place k) :
    ∃! a, FormExponent π v a ∧ a ≤ N v := by
  obtain ⟨a, ha, hmin⟩ := hn v
  exact ⟨a, ⟨ha, hmin.2 (hv v)⟩, fun _ hb => exponent_unique hb.1 ha⟩

end Local

section Application

variable {k : Fld} [NumberField k]

/-- Spherical operators T (left summand) and S (right summand), away from
the prescribed ideal level N. -/
abbrev Good (N : Ideal (𝓞 k)) := {v : Place k // ¬ v.asIdeal ∣ N}
abbrev Operators (N : Ideal (𝓞 k)) := Good N ⊕ Good N

def eigenvalues (N : Ideal (𝓞 k)) (π : CF k) : Operators N → ℂ
  | .inl v => (√(RamanujanSelberg.q v.val) : ℂ) * (satI {π} v.val).sum
  | .inr v => (satI {π} v.val).prod

/-- The ray-principal normalization uses the generator at the selected
prime, with the sign condition at every real embedding. -/
structure RayGenerator {N : Ideal (𝓞 k)} (p : Good N) (w : 𝓞 k) : Prop where
  generates : p.val.asIdeal = Ideal.span {w}
  congruent : w - 1 ∈ N
  positive : ∀ f : k →+* ℝ, 0 < f (w : k)

omit [NumberField ↥k] in
theorem RayGenerator.nonzero {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}
    (h : RayGenerator p w) : (w : k) ≠ 0 := by
  intro hw
  have hz : w = 0 := (Subalgebra.coe_eq_zero _).mp hw
  apply p.val.ne_bot
  rw [h.generates, hz, Ideal.span_singleton_eq_bot.mpr rfl]

/-- Classical local and archimedean comparison for the cuspidal summands.
There is no preferred character and no preferred summand in these data. -/
structure CuspData (N : Ideal (𝓞 k)) (π : CF k) : Prop where
  rank : π.rk = 2
  center : Cen π.f.1 0
  trivialWeight : π.f.Wt (fun _ _ => 0)
  vectors : ∀ v : Place k, LocalVector π v (multiplicity v.asIdeal N)
  newvectors : Newvectors π

/-- The conclusion of the cohomological reduction, with both eigenvalues
and the local bound, including at primes dividing the original level. -/
def Matches (N : Ideal (𝓞 k)) (θ : Operators N → ℂ) (π : CF k) : Prop :=
  ParallelTwo π ∧
  (∀ v : Good N, θ (.inl v) = (√(RamanujanSelberg.q v.val) : ℂ) * (satI {π} v.val).sum ∧
       θ (.inr v) = (satI {π} v.val).prod) ∧
  (∀ v : Place k, ∃! a, FormExponent π v a ∧ a ≤ multiplicity v.asIdeal N)

theorem Matches.good_exponent {N : Ideal (𝓞 k)} {θ : Operators N → ℂ}
    {π : CF k} (h : Matches N θ π) (v : Good N) :
    FormExponent π v.val 0 := by
  obtain ⟨a, ⟨ha, hle⟩, _⟩ := h.2.2 v.val
  rw [multiplicity_eq_zero_of_not_dvd v.property] at hle
  exact (Nat.eq_zero_of_le_zero hle) ▸ ha

variable {J H C L D B V R : Type} [Fintype J]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup L] [Module ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
  {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k} {π : J → CF k}
  {A : Comparison (Operators N) H C L D}

/-- On the residual spectrum every branch acts through its determinant.
The map det need only be defined on the good prime ideals and act
trivially on positive ray-principal prime ideals. -/
structure ResidualAt (S : Spectrum A J V R (fun j => eigenvalues N (π j)))
    (p : Good N) where
  det : Good N → Module.End ℂ R
  ray : ∀ (v : Good N) (u : 𝓞 k), v.val.asIdeal = Ideal.span {u} →
      u - 1 ∈ N → (∀ f : k →+* ℝ, 0 < f (u : k)) → det v = 1
  branches : ∀ y, S.res (A.harmonic (.inl p) y) =
      (∑ _ : Fin (Ideal.absNorm p.val.asIdeal), det p (S.res y)) + det p (S.res y)

omit [Fintype J] in
theorem residual_at_ray (hw : RayGenerator p w)
    {S : Spectrum A J V R (fun j => eigenvalues N (π j))} (D₀ : ResidualAt S p) :
    ∀ y, S.res (A.harmonic (.inl p) y) = (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • S.res y := by
  intro y
  rw [D₀.branches, D₀.ray p w hw.generates hw.congruent hw.positive, add_smul,
    one_smul, Nat.cast_smul_eq_nsmul]
  simp [add_comm]

/-- Lemma 6, relative to a classical cohomological comparison. In the input,
the eigenvalue condition on the ordinary cohomology is the only hypothesis
that selects a system of eigenvalues. -/
theorem taylor_cusp (hw : RayGenerator p w)
    (G : Boundary A B (.inl p) w (Ideal.absNorm p.val.asIdeal))
    (S : Spectrum A J V R (fun j => eigenvalues N (π j))) (D₀ : ResidualAt S p)
    (hπ : ∀ j, CuspData N (π j)) {θ : Operators N → ℂ} {x : H}
    (hx : x ≠ 0) (he : ∀ i, A.ordinary i x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ := by
  have hp := norm_pos_of_totally_positive hw.nonzero hw.positive
  obtain ⟨j, hj⟩ := realize G hp (congrArg Ideal.absNorm hw.generates) hx he hn S (residual_at_ray hw D₀)
  have hd := hπ j
  refine ⟨π j, parallel_of_trivial hd.rank hd.center hd.trivialWeight, ?_, ?_⟩
  · intro v
    exact ⟨hj (.inl v), hj (.inr v)⟩
  · exact conductor_le hd.newvectors _ hd.vectors

/-- Composing with the arithmetic theorem in ArbitraryES. The three
arithmetic inputs are explicit arguments. -/
theorem taylor_arithmetic (corresp : Correspondence k) (forms : Forms) (ep : EveryPlace)
    (hw : RayGenerator p w)
    (G : Boundary A B (.inl p) w (Ideal.absNorm p.val.asIdeal))
    (S : Spectrum A J V R (fun j => eigenvalues N (π j))) (D₀ : ResidualAt S p)
    (hπ : ∀ j, CuspData N (π j)) {θ : Operators N → ℂ} {x : H}
    (hx : x ≠ 0) (he : ∀ i, A.ordinary i x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ ∧ Conclusion σ := by
  obtain ⟨σ, hσ⟩ := taylor_cusp hw G S D₀ hπ hx he hn
  exact ⟨σ, hσ, arbitrary_field corresp forms ep σ hσ.1⟩

end Application
end NumberFieldES.Taylor

#print axioms NumberFieldES.Taylor.vanishing
#print axioms NumberFieldES.Taylor.realize
#print axioms NumberFieldES.Taylor.norm_nonneg_of_totally_positive
#print axioms NumberFieldES.Taylor.parallel_of_trivial
#print axioms NumberFieldES.Taylor.taylor_cusp
#print axioms NumberFieldES.Taylor.taylor_arithmetic

