import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-!
# Rational structural rank on cyclic orbits

F is the coefficient field and K the logarithm field. Both have characteristic zero.
The rational annihilator definition is identified with function-field rank in bsw_equivalence.
No geometry or p-adic transcendence theorem is postulated as an axiom.
-/

noncomputable section
namespace OrbitRanks

open Matrix
variable {F K : Type*} [Field F] [Field K]
variable {d h k : ℕ}

/-- Evaluation of a rational linear form on the entries. -/
def pairing [CharZero K] (C : Matrix (Fin d) (Fin k) ℚ) (M : Matrix (Fin d) (Fin k) K) : K :=
  ∑ r, ∑ j, (C r j : K) * M r j

/-- A witness satisfies all rational linear equations of the original matrix. -/
def Admissible [CharZero K] [CharZero F] (L : Matrix (Fin d) (Fin k) K) (M : Matrix (Fin d) (Fin k) F) : Prop :=
  ∀ C : Matrix (Fin d) (Fin k) ℚ, pairing C L = 0 → pairing C M = 0

/-- The maximum rank in the rationally defined matrix space, evaluated over F. -/
def structuralRank [CharZero K] (F : Type*) [Field F] [CharZero F]
    (L : Matrix (Fin d) (Fin k) K) : ℕ :=
  sSup {n : ℕ | ∃ M : Matrix (Fin d) (Fin k) F, Admissible L M ∧ M.rank = n}

section Specializations

variable [CharZero F] [CharZero K] {s : ℕ}

/-- Evaluating every rational linear form is linear in its coefficients. -/
def evalForms (L : Matrix (Fin d) (Fin k) K) : Matrix (Fin d) (Fin k) ℚ →ₗ[ℚ] K where
  toFun C := pairing C L
  map_add' C D := by
    simp [pairing, add_mul, Finset.sum_add_distrib]
  map_smul' t C := by
    simp [pairing, Rat.smul_def, Finset.mul_sum, mul_assoc]

theorem eval_single (L : Matrix (Fin d) (Fin k) K) (i : Fin d) (j : Fin k) :
    evalForms L (Matrix.single i j 1) = L i j := by
  change pairing _ _ = _
  unfold pairing
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro t _ h
      simp [Ne.symm h]
    · simp
  · intro t _ h
    simp [Ne.symm h]
  · simp

/-- A witness is exactly the image under an entrywise rational-linear map. -/
theorem admissible_iff_map (L : Matrix (Fin d) (Fin k) K) (M : Matrix (Fin d) (Fin k) F) :
    Admissible L M ↔ ∃ T : K →ₗ[ℚ] F, ∀ i j, M i j = T (L i j) := by
  constructor
  · intro hm
    let p := evalForms L
    let q := evalForms M
    obtain ⟨g, hg⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
    obtain ⟨T, ht⟩ := (q.comp g).exists_extend
    have h (C : Matrix (Fin d) (Fin k) ℚ) : q C = T (p C) := by
      have hp : p (C - g (p.rangeRestrict C)) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact (congrArg Subtype.val (LinearMap.congr_fun hg (p.rangeRestrict C))).symm
      have hq : q (C - g (p.rangeRestrict C)) = 0 := hm _ hp
      rw [map_sub, sub_eq_zero] at hq
      exact hq.trans (LinearMap.congr_fun ht (p.rangeRestrict C)).symm
    refine ⟨T, fun i j => ?_⟩
    simpa only [p, q, eval_single] using h (Matrix.single i j 1)
  · rintro ⟨T, ht⟩ C hc
    have heq : pairing C M = T (pairing C L) := by
      simp only [pairing, ht, map_sum, ← Rat.smul_def, map_smul]
    rw [heq, hc, map_zero]

/-- A specialization of the linear pencil from the entry decomposition. -/
def pencil (A : Fin s → Matrix (Fin d) (Fin k) ℚ) (x : Fin s → F) :
    Matrix (Fin d) (Fin k) F :=
  Matrix.of fun i j => ∑ t, A t i j • x t

theorem admissible_iff_pencil (A : Fin s → Matrix (Fin d) (Fin k) ℚ)
    (β : Fin s → K) (hb : LinearIndependent ℚ β) (M : Matrix (Fin d) (Fin k) F) :
    Admissible (pencil A β) M ↔ ∃ x : Fin s → F, M = pencil A x := by
  rw [admissible_iff_map]
  constructor
  · rintro ⟨T, ht⟩
    refine ⟨T ∘ β, ?_⟩
    ext i j
    rw [ht]
    simp only [pencil, of_apply, Function.comp_apply, map_sum, map_smul]
  · rintro ⟨x, rfl⟩
    obtain ⟨T, ht⟩ := ((Finsupp.linearCombination ℚ x).comp hb.repr).exists_extend
    have tb (t : Fin s) : T (β t) = x t := by
      have h := LinearMap.congr_fun ht
        (⟨β t, Submodule.subset_span (Set.mem_range_self t)⟩ :
          Submodule.span ℚ (Set.range β))
      let b : Submodule.span ℚ (Set.range β) :=
        ⟨β t, Submodule.subset_span (Set.mem_range_self t)⟩
      change T (β t) = (Finsupp.linearCombination ℚ x) (hb.repr b) at h
      rw [hb.repr_eq_single t b rfl, Finsupp.linearCombination_single, one_smul] at h
      exact h
    refine ⟨T, fun i j => ?_⟩
    simp only [pencil, of_apply, map_sum, map_smul, tb]

theorem structuralRank_pencil (A : Fin s → Matrix (Fin d) (Fin k) ℚ)
    (β : Fin s → K) (hb : LinearIndependent ℚ β) :
    structuralRank F (pencil A β) = sSup (Set.range fun x : Fin s → F => (pencil A x).rank) := by
  unfold structuralRank
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, admissible_iff_pencil A β hb, Set.mem_range]
  constructor
  · rintro ⟨M, ⟨x, rfl⟩, hr⟩
    exact ⟨x, hr⟩
  · rintro ⟨x, hx⟩
    exact ⟨pencil A x, ⟨x, rfl⟩, hx⟩

end Specializations

section Minors

private theorem choose_columns {n : ℕ} (M : Matrix (Fin d) (Fin k) K) (hr : M.rank = n) :
    ∃ c : Fin n → Fin k, (M.submatrix id c).rank = n := by
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective a ha
  have hc : Fintype.card ι = n := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi, Set.finrank, hs,
      ← rank_eq_finrank_span_cols, hr]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ?_⟩
  have hli : LinearIndependent K (M.submatrix id (a ∘ e)).col :=
    hi.comp e e.injective
  simpa only [Fintype.card_fin, Set.finrank, rank_eq_finrank_span_cols] using
    (linearIndependent_iff_card_eq_finrank_span.mp hli).symm

private theorem maximal_minor (M : Matrix (Fin d) (Fin k) K) :
    ∃ (a : Fin M.rank → Fin d) (b : Fin M.rank → Fin k), (M.submatrix a b).det ≠ 0 := by
  obtain ⟨b, hb⟩ := choose_columns M rfl
  obtain ⟨a, ha⟩ := choose_columns (M.submatrix id b)ᵀ
    ((rank_transpose _).trans hb)
  have ht : (M.submatrix a b).rank = M.rank := by
    rw [← rank_transpose]
    exact ha
  have hi : LinearIndependent K (M.submatrix a b).col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, Fintype.card_fin, ← rank_eq_finrank_span_cols, ht]
  refine ⟨a, b, ?_⟩
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hi))).ne_zero

private theorem minor_bound {n : ℕ} (M : Matrix (Fin d) (Fin k) F)
    (a : Fin n → Fin d) (b : Fin n → Fin k) (hd : (M.submatrix a b).det ≠ 0) :
    n ≤ M.rank := by
  have hl := rank_submatrix_le M a b
  rwa [rank_of_det_ne_zero hd, Fintype.card_fin] at hl

private theorem map_minor {R : Type*} [CommRing R]
    (P : Matrix (Fin d) (Fin k) R) (f : R →+* F)
    {n : ℕ} (a : Fin n → Fin d) (b : Fin n → Fin k) :
    ((P.map f).submatrix a b).det = f ((P.submatrix a b).det) := by
  rw [Matrix.submatrix_map, RingHom.map_det, RingHom.mapMatrix_apply]


/-- A field embedding preserves every minor that witnesses the rank. -/
theorem rank_base_change (M : Matrix (Fin d) (Fin k) K) (f : K →+* F) :
    (M.map f).rank = M.rank := by
  apply le_antisymm
  · obtain ⟨a,b,hd⟩ := maximal_minor (M.map f)
    rw [map_minor, map_ne_zero] at hd
    exact minor_bound M a b hd
  · obtain ⟨a,b,hd⟩ := maximal_minor M
    apply minor_bound _ a b
    rwa [map_minor, map_ne_zero]

end Minors

section Generic
variable {s : ℕ}

abbrev Poly (s : ℕ) := MvPolynomial (Fin s) ℚ

/-- The matrix with independent indeterminates, before passing to fractions. -/
def formalMatrix (A : Fin s → Matrix (Fin d) (Fin k) ℚ) :
    Matrix (Fin d) (Fin k) (Poly s) :=
  Matrix.of fun i j => ∑ t, MvPolynomial.C (A t i j) * MvPolynomial.X t

/-- Function-field rank of the linear pencil, as in BSW Definition 5.1. -/
def genericRank (A : Fin s → Matrix (Fin d) (Fin k) ℚ) : ℕ :=
  ((formalMatrix A).map (algebraMap (Poly s) (FractionRing (Poly s)))).rank

private theorem specialize [CharZero F] (A : Fin s → Matrix (Fin d) (Fin k) ℚ)
    (x : Fin s → F) :
    (formalMatrix A).map (MvPolynomial.aeval x).toRingHom = pencil A x := by
  ext i j
  simp [formalMatrix, pencil, Rat.smul_def]

private theorem eval_specialize [CharZero F] (A : Fin s → Matrix (Fin d) (Fin k) ℚ)
    (x : Fin s → ℚ) :
    (formalMatrix A).map ((algebraMap ℚ F).comp (MvPolynomial.eval x)) =
      pencil A (fun i => (x i : F)) := by
  ext i j
  simp [formalMatrix, pencil, Rat.smul_def]

/-- Over every characteristic-zero field, the maximum specialization rank
equals the rank over the rational function field. -/
theorem maximum_generic [CharZero F] (A : Fin s → Matrix (Fin d) (Fin k) ℚ) :
    IsGreatest (Set.range fun x : Fin s → F => (pencil A x).rank) (genericRank A) := by
  let P := formalMatrix A
  let ι := algebraMap (Poly s) (FractionRing (Poly s))
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have upper (x : Fin s → F) : (pencil A x).rank ≤ genericRank A := by
    rw [← specialize]
    obtain ⟨a, b, hab⟩ := maximal_minor (P.map (MvPolynomial.aeval x).toRingHom)
    apply minor_bound (P.map ι) a b
    rw [map_minor] at hab ⊢
    intro hz
    have hz' := hinj (hz.trans (map_zero ι).symm)
    exact hab (by rw [hz', map_zero])
  constructor
  · obtain ⟨a, b, hab⟩ := maximal_minor (P.map ι)
    rw [map_minor] at hab
    have hx : ∃ x : Fin s → ℚ, MvPolynomial.eval x (P.submatrix a b).det ≠ 0 := by
      by_contra! h
      have hz : (P.submatrix a b).det = 0 := MvPolynomial.funext (fun x => by
        rw [h x, map_zero])
      exact hab (by rw [hz, map_zero])
    obtain ⟨x, hx⟩ := hx
    refine ⟨fun i => (x i : F), le_antisymm (upper _) ?_⟩
    change (P.map ι).rank ≤ (pencil A (fun i => (x i : F))).rank
    rw [← eval_specialize (F := F) A x]
    apply minor_bound _ a b
    rw [map_minor, RingHom.comp_apply]
    exact (map_ne_zero (algebraMap ℚ F)).mpr hx
  · rintro _ ⟨x, rfl⟩
    exact upper x

/-- The two definitions agree for every rational decomposition with
linearly independent coefficients, including any rational entry basis. -/
theorem bsw_equivalence [CharZero F] [CharZero K]
    (A : Fin s → Matrix (Fin d) (Fin k) ℚ) (β : Fin s → K) (hb : LinearIndependent ℚ β) :
    structuralRank F (pencil A β) = genericRank A := by
  rw [structuralRank_pencil A β hb]
  exact (maximum_generic (F := F) A).csSup_eq

end Generic

theorem structuralRank_of_full [CharZero F] [CharZero K] {L : Matrix (Fin d) (Fin k) K}
    {M : Matrix (Fin d) (Fin k) F} (hM : Admissible L M) (hr : M.rank = k) :
    structuralRank F L = k := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨M, hM, hr⟩, ?_⟩
  rintro n ⟨N, _, rfl⟩
  exact rank_le_width N

/-- Evaluation rows of degrees 1 through h, at k distinct nonzero nodes. -/
def powers (h : ℕ) (z : Fin k → F) : Matrix (Fin h) (Fin k) F :=
  Matrix.of fun a j => z j ^ (a.val + 1)

theorem powers_rank (h : ℕ) (z : Fin k → F) (hz : Function.Injective z)
    (h0 : ∀ j, z j ≠ 0) : (powers h z).rank = min h k := by
  let W : Matrix (Fin h) (Fin k) F := Matrix.of fun a j => z j ^ a.val
  have fac : powers h z = W * diagonal z := by
    ext i j
    simp only [powers, W, of_apply, mul_diagonal, pow_succ]
  have hd : (diagonal z).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun j _ => h0 j
  rw [fac, rank_mul_eq_left_of_det_ne_zero _ _ hd]
  refine le_antisymm (le_min (rank_le_height _) (rank_le_width _)) ?_
  let row := Fin.castLE (min_le_left h k)
  let col := Fin.castLE (min_le_right h k)
  have inj : Function.Injective (z ∘ col) :=
    hz.comp (Fin.castLE_injective _)
  have sq : W.submatrix row col = (vandermonde (z ∘ col))ᵀ := by
    ext i j
    rw [transpose_apply, vandermonde_apply]
    rfl
  have low := rank_submatrix_le W row col
  rw [sq, rank_transpose, rank_of_det_ne_zero (det_vandermonde_ne_zero_iff.mpr inj),
    Fintype.card_fin] at low
  exact low

theorem repeat_rank (W : Matrix (Fin h) (Fin k) F) (e : Fin d → Fin h)
    (he : Function.Surjective e) : (W.submatrix e id).rank = W.rank := by
  refine le_antisymm (rank_submatrix_le _ _ _) ?_
  obtain ⟨f, hf⟩ := he.hasRightInverse
  have recover : (W.submatrix e id).submatrix f id = W := by
    ext i j
    simp only [submatrix_apply, id_eq, hf i]
  have bound := rank_submatrix_le (W.submatrix e id) f (id : Fin k → Fin k)
  rwa [recover] at bound

variable [Algebra F K]

/-- The orbit matrix in arbitrary algebraic coordinates. The row map e
records the exponent of each eigenvalue, indexed starting at zero. -/
def orbit (B : Matrix (Fin d) (Fin d) F) (u : Fin d → K)
    (e : Fin d → Fin h) (z : Fin k → F) : Matrix (Fin d) (Fin k) K :=
  B.map (algebraMap F K) *
    (diagonal u * (powers h (algebraMap F K ∘ z)).submatrix e id)

theorem ordinary_rank (B : Matrix (Fin d) (Fin d) F) (u : Fin d → K)
    (e : Fin d → Fin h) (z : Fin k → F)
    (hB : B.det ≠ 0) (hu : LinearIndependent F u)
    (he : Function.Surjective e) (hz : Function.Injective z) (h0 : ∀ j, z j ≠ 0) :
    (orbit B u e z).rank = min h k := by
  have hi := (algebraMap F K).injective
  have hB' : (B.map (algebraMap F K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero (algebraMap F K)).mpr hB
  have hu' : (diagonal u).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ => hu.ne_zero i
  unfold orbit
  rw [rank_mul_eq_right_of_det_ne_zero _ _ hB', rank_mul_eq_right_of_det_ne_zero _ _ hu',
    repeat_rank _ _ he]
  exact powers_rank _ _ (hi.comp hz) (fun j => (map_ne_zero (algebraMap F K)).mpr (h0 j))

variable [CharZero F] [CharZero K]

/-- The coefficient of a single eigencoordinate in a rational relation. -/
def atom (C : Matrix (Fin d) (Fin k) ℚ) (v : Fin d → F) (b : Fin k → F) : F :=
  ∑ r, ∑ j, (C r j : F) * (v r * b j)

omit [CharZero K] in
theorem interchange {r : ℕ} (f : Fin d → Fin k → Fin r → K) :
    (∑ r, ∑ j, ∑ i, f r j i) = ∑ i, ∑ r, ∑ j, f r j i := by
  simp_rw [show ∀ r, (∑ j, ∑ i, f r j i) = ∑ i, ∑ j, f r j i from
    fun r => Finset.sum_comm]
  exact Finset.sum_comm

omit [CharZero F] in
theorem pairing_orbit (C : Matrix (Fin d) (Fin k) ℚ)
    (B : Matrix (Fin d) (Fin d) F) (u : Fin d → K)
    (e : Fin d → Fin h) (z : Fin k → F) :
    pairing C (orbit B u e z) =
      ∑ i, atom C (fun r => B r i) (powers h z (e i)) • u i := by
  have entry (r : Fin d) (j : Fin k) :
      orbit B u e z r j =
        ∑ i, algebraMap F K (B r i) * (u i * algebraMap F K (powers h z (e i) j)) := by
    unfold orbit
    rw [Matrix.mul_apply]
    simp only [diagonal_mul, submatrix_apply, id_eq, Matrix.map_apply, powers,
      of_apply, Function.comp_apply, map_pow]
  simp only [pairing, entry,
    atom, Algebra.smul_def, map_sum, map_mul, map_ratCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [interchange]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

omit [CharZero F] in
theorem atom_conjugate (C : Matrix (Fin d) (Fin k) ℚ) (v : Fin d → F)
    (b : Fin k → F) (g : F ≃+* F) :
    atom C (g ∘ v) (g ∘ b) = g (atom C v b) := by
  simp only [atom, map_sum, map_mul, map_ratCast, Function.comp_apply]

theorem pairing_product {r : ℕ} (C : Matrix (Fin d) (Fin k) ℚ)
    (U : Matrix (Fin d) (Fin r) F) (V : Matrix (Fin r) (Fin k) F) :
    pairing C (U * V) = ∑ i, atom C (fun r => U r i) (V i) := by
  simp only [pairing, mul_apply, Finset.mul_sum, atom]
  exact interchange _

/-- For each target exponent a+1, choose a column and a field automorphism
carrying its row of powers to the target row. The chosen columns must
be independent. The paper proves existence by Galois averaging and Rado. -/
structure Selection (B : Matrix (Fin d) (Fin d) F) (e : Fin d → Fin h) (z : Fin k → F) where
  pick : Fin d → Fin d
  conjg : Fin d → F ≃+* F
  rows : ∀ a, conjg a ∘ powers h z (e (pick a)) = powers d z a
  indep : (Matrix.of fun r a => conjg a (B r (pick a))).det ≠ 0

variable {B : Matrix (Fin d) (Fin d) F} {u : Fin d → K} {e : Fin d → Fin h} {z : Fin k → F}

def Selection.matrix (s : Selection B e z) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun r a => s.conjg a (B r (s.pick a))

theorem Selection.admissible (s : Selection B e z) (hu : LinearIndependent F u) :
    Admissible (orbit B u e z) (s.matrix * powers d z) := by
  intro C hc
  rw [pairing_orbit] at hc
  have vanish := Fintype.linearIndependent_iff.mp hu _ hc
  rw [pairing_product]
  apply Finset.sum_eq_zero
  intro a _
  rw [← s.rows a]
  change atom C (s.conjg a ∘ fun r => B r (s.pick a))
    (s.conjg a ∘ powers h z (e (s.pick a))) = 0
  rw [atom_conjugate, vanish, map_zero]

theorem structural_rank (s : Selection B e z) (hu : LinearIndependent F u)
    (hz : Function.Injective z) (h0 : ∀ j, z j ≠ 0) (hk : k ≤ d) :
    structuralRank F (orbit B u e z) = k := by
  apply structuralRank_of_full (s.admissible hu)
  have hs : s.matrix.det ≠ 0 := s.indep
  rw [rank_mul_eq_right_of_det_ne_zero _ _ hs, powers_rank _ z hz h0, min_eq_right hk]

/-- In the spectral model, equality holds exactly up to the number of active exponents. -/
theorem threshold (s : Selection B e z) (hB : B.det ≠ 0) (hu : LinearIndependent F u)
    (he : Function.Surjective e) (hz : Function.Injective z)
    (h0 : ∀ j, z j ≠ 0) (hk : k ≤ d) :
    ((orbit B u e z).rank = structuralRank F (orbit B u e z) ↔ k ≤ h) := by
  rw [ordinary_rank B u e z hB hu he hz h0, structural_rank s hu hz h0 hk, min_eq_right_iff]

private theorem pair_row (L : Matrix (Fin d) (Fin k) K) (r : Fin d) (c : Fin k → ℚ) :
    pairing (Matrix.of fun a t => if a = r then c t else 0) L =
      ∑ t, (c t : K) * L r t := by
  unfold pairing
  rw [Finset.sum_eq_single r]
  · simp
  · intro a _ hne
    simp [hne]
  · simp

omit [Algebra F K] in
/-- No rational relation on the columns can survive a full-rank witness. -/
theorem rational_columns {L : Matrix (Fin d) (Fin k) K}
    {M : Matrix (Fin d) (Fin k) F} (hm : Admissible L M) (hr : M.rank = k) :
    LinearIndependent ℚ L.col := by
  have hind : LinearIndependent F M.col := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    simpa only [Fintype.card_fin, Set.finrank, Matrix.rank_eq_finrank_span_cols] using hr.symm
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have test (r : Fin d) : ∑ t, (c t : F) * M r t = 0 := by
    let C : Matrix (Fin d) (Fin k) ℚ := Matrix.of fun a t => if a = r then c t else 0
    have hz : pairing C L = 0 := by
      have hl := congrFun hc r
      simpa [C, pair_row, Finset.sum_apply, Matrix.col, Rat.smul_def] using hl
    simpa [C, pair_row] using hm C hz
  have eq : ∑ t, (c t : F) • M.col t = 0 := by
    ext r
    simpa [Finset.sum_apply, Matrix.col] using test r
  exact Rat.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ eq j)

theorem Selection.rationally_independent (s : Selection B e z) (hu : LinearIndependent F u)
    (hz : Function.Injective z) (h0 : ∀ j, z j ≠ 0) (hk : k ≤ d) :
    LinearIndependent ℚ (orbit B u e z).col := by
  apply rational_columns (s.admissible hu)
  have hs : s.matrix.det ≠ 0 := s.indep
  rw [rank_mul_eq_right_of_det_ne_zero _ _ hs, powers_rank _ z hz h0, min_eq_right hk]

/-- A set of exponents, in any order, gives pairwise distinct nodes. -/
def nodes {n : ℕ} (ζ : F) (J : Fin k ↪ Fin n) : Fin k → F :=
  fun j => ζ ^ (J j).val

/-- All proper subsets of a prime cyclic orbit have the stated ranks,
given the spectral data and the independent representatives. -/
theorem cyclic_orbit {n : ℕ} (hn : 5 ≤ n) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (J : Fin k ↪ Fin n) (hk : k < n)
    (hd : d = n - 1) (hh : h = n - 1 - n / 3)
    (s : Selection B e (nodes ζ J)) (hB : B.det ≠ 0)
    (hu : LinearIndependent F u) (he : Function.Surjective e) :
    let L := orbit B u e (nodes ζ J)
    LinearIndependent ℚ L.col ∧ L.rank = min (n - 1 - n / 3) k ∧ structuralRank F L = k ∧
    (L.rank = structuralRank F L ↔ k ≤ n - 1 - n / 3) ∧
    structuralRank F L - L.rank = k - (n - 1 - n / 3) := by
  have hz : Function.Injective (nodes ζ J) := by
    intro i j hij
    exact J.injective (Fin.ext (hζ.pow_inj (J i).isLt (J j).isLt hij))
  have h0 : ∀ j, nodes ζ J j ≠ 0 := fun _ => pow_ne_zero _ (hζ.ne_zero (by omega))
  have hkd : k ≤ d := by omega
  dsimp only
  refine ⟨s.rationally_independent hu hz h0 hkd, ?_⟩
  rw [ordinary_rank B u e _ hB hu he hz h0, structural_rank s hu hz h0 hkd, hh]
  omega

/-- In eigen-coordinates one may choose the original column for each target,
provided each required change of root is realized by a field automorphism. -/
def eigenSelection (e : Fin d → Fin h) (z : Fin k → F)
    (g : Fin d → F ≃+* F)
    (hg : ∀ a, g a ∘ powers h z (e a) = powers d z a) :
    Selection (1 : Matrix (Fin d) (Fin d) F) e z where
  pick := id
  conjg := g
  rows := hg
  indep := by
    have eq : (Matrix.of fun (r a : Fin d) => g a
        ((1 : Matrix (Fin d) (Fin d) F) r (id a))) = 1 := by
      ext r a
      simp only [of_apply, id_eq, one_apply]
      split <;> simp
    rw [eq, det_one]
    exact one_ne_zero

section Cyclotomic

variable [Normal ℚ F]

/-- Transitivity on the nontrivial powers of a primitive root of prime order. -/
theorem root_transport {n : ℕ} (hp : n.Prime) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    {a b : ℕ} (ha : 0 < a) (ha' : a < n) (hb : 0 < b) (hb' : b < n) :
    ∃ g : F ≃+* F, g (ζ ^ a) = ζ ^ b := by
  have prim {t : ℕ} (ht : 0 < t) (ht' : t < n) : IsPrimitiveRoot (ζ ^ t) n :=
    hζ.pow_of_coprime t (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht ht')).symm
  have conj : IsConjRoot ℚ (ζ ^ b) (ζ ^ a) := by
    unfold IsConjRoot
    rw [← Polynomial.cyclotomic_eq_minpoly_rat (prim hb hb') hp.pos,
      ← Polynomial.cyclotomic_eq_minpoly_rat (prim ha ha') hp.pos]
  obtain ⟨g, hg⟩ := isConjRoot_iff_exists_algEquiv.mp conj
  exact ⟨g.toRingEquiv, hg⟩

/-- With the identity eigenbasis, no representatives are assumed.
The normal coefficient field may be the algebraic closure of the rationals. -/
theorem prime_eigenbasis {n : ℕ} (hp : n.Prime) (hn : 5 ≤ n)
    {ζ : F} (hζ : IsPrimitiveRoot ζ n) (J : Fin k ↪ Fin n) (hk : k < n)
    (hd : d = n - 1) (hh : h = n - 1 - n / 3)
    (hu : LinearIndependent F u) (he : Function.Surjective e) :
    let L := orbit (1 : Matrix (Fin d) (Fin d) F) u e (nodes ζ J)
    LinearIndependent ℚ L.col ∧ L.rank = min (n - 1 - n / 3) k ∧ structuralRank F L = k ∧
    (L.rank = structuralRank F L ↔ k ≤ n - 1 - n / 3) ∧
    structuralRank F L - L.rank = k - (n - 1 - n / 3) := by
  have act (a : Fin d) : ∃ g : F ≃+* F, g (ζ ^ ((e a).val + 1)) = ζ ^ (a.val + 1) :=
    root_transport hp hζ (by omega) (by have := (e a).isLt; omega) (by omega) (by omega)
  choose g hg using act
  have rows (a : Fin d) :
      g a ∘ powers h (nodes ζ J) (e a) = powers d (nodes ζ J) a := by
    funext j
    simp only [Function.comp_apply, powers, of_apply, nodes]
    rw [← pow_mul, Nat.mul_comm, pow_mul, map_pow, hg, ← pow_mul, Nat.mul_comm, pow_mul]
  exact cyclic_orbit hn hζ J hk hd hh (eigenSelection e _ g rows)
    (by rw [det_one]; exact one_ne_zero) hu he

end Cyclotomic

/-- The regular-differential inequality for a=1 gives all active exponents.
A second row can increase a multiplicity but cannot enlarge this interval. -/
theorem active_exponents {n b : ℕ} (hb' : b < n) :
    (n < 3 * b ↔ 1 ≤ n - b ∧ n - b ≤ n - 1 - n / 3) := by omega

/-- Rows in the order dx/y², dx/y³, dx/y⁴, x dx/y⁴. -/
def fiveRows : Fin 4 → Fin 3 := ![2, 1, 0, 0]

/-- Any four of the five orbit points, in the differential eigenbasis. -/
theorem five_orbit [Normal ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ 5)
    (J : Fin 4 ↪ Fin 5) {v : Fin 4 → K} (hv : LinearIndependent F v) :
    let L := orbit (1 : Matrix (Fin 4) (Fin 4) F) v fiveRows (nodes ζ J)
    LinearIndependent ℚ L.col ∧ L.rank = 3 ∧ structuralRank F L = 4 := by
  have hs : Function.Surjective fiveRows := by
    intro i
    revert i
    decide
  have h := prime_eigenbasis (by decide : Nat.Prime 5) (by decide) hζ J
    (by decide) (by decide) (by decide) hv hs
  exact ⟨h.1, h.2.1, h.2.2.1⟩

section Graph

/-- The product-basis matrix on the graph of complex multiplication. -/
def graph (ι x : K) : Matrix (Fin 2) (Fin 2) K :=
  !![x, ι * x; ι * x, -x]

private theorem real_part_zero {ι : K} (hi : ι * ι = -1)
    (a b : ℚ) (he : (a : K) + (b : K) * ι = 0) : a = 0 := by
  have hq : a ^ 2 + b ^ 2 = 0 := by
    apply Rat.cast_injective (α := K)
    rw [Rat.cast_add, Rat.cast_pow, Rat.cast_pow, Rat.cast_zero]
    calc
      _ = (a : K) ^ 2 - (b : K) ^ 2 * (ι * ι) := by rw [hi]; ring
      _ = ((a : K) + (b : K) * ι) * ((a : K) - (b : K) * ι) := by ring
      _ = 0 := by rw [he, zero_mul]
  exact sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp hq).1

theorem graph_structural {ι x : K} (hi : ι * ι = -1) (hx : x ≠ 0) :
    structuralRank ℚ (graph ι x) = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
  have rankM : M.rank = 2 := by
    have hd : M.det ≠ 0 := by simp [M, det_fin_two]
    rw [rank_of_det_ne_zero hd, Fintype.card_fin]
  refine structuralRank_of_full ?_ rankM
  intro C hc
  have he : (((C 0 0 - C 1 1 : ℚ) : K) + ((C 0 1 + C 1 0 : ℚ) : K) * ι) * x = 0 := by
    rw [← hc]
    simp [graph, pairing, Fin.sum_univ_two]
    ring
  have hz := real_part_zero hi _ _ ((mul_eq_zero.mp he).resolve_right hx)
  simpa [pairing, M, Fin.sum_univ_two, sub_eq_add_neg] using hz

omit [CharZero K] in
theorem graph_ordinary {ι x : K} (hi : ι * ι = -1) (hx : x ≠ 0) :
    (graph ι x).rank = 1 := by
  let V : Matrix (Fin 2) (Fin 1) K := !![1; ι]
  let W : Matrix (Fin 1) (Fin 2) K := !![x, ι * x]
  have fac : graph ι x = V * W := by
    apply Matrix.ext_iff.mp
    simp [Fin.forall_fin_two, graph, V, W, Matrix.mul_apply, ← mul_assoc, hi]
  refine le_antisymm ?_ ?_
  · rw [fac]
    exact (rank_mul_le_left _ _).trans (rank_le_width V)
  · let f : Fin 1 → Fin 2 := fun _ => 0
    have hd : ((graph ι x).submatrix f f).det ≠ 0 := by
      simpa [det_fin_one, f, graph] using hx
    have hb := rank_submatrix_le (graph ι x) f f
    rwa [rank_of_det_ne_zero hd, Fintype.card_fin] at hb

theorem graph_counterexample {ι x : K} (hi : ι * ι = -1) (hx : x ≠ 0) :
    (graph ι x).rank = 1 ∧ structuralRank ℚ (graph ι x) = 2 :=
  ⟨graph_ordinary hi hx, graph_structural hi hx⟩

/-- A closed test over ℂ of the matrix assertion alone. -/
theorem explicit_matrix :
    (graph Complex.I 1).rank = 1 ∧ structuralRank ℚ (graph Complex.I 1) = 2 :=
  graph_counterexample Complex.I_mul_I one_ne_zero

end Graph

end OrbitRanks

end
