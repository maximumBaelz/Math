import OrbitRanks
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Filter Topology
namespace OrbitRanks.DyadicCurve
open scoped Classical

abbrev K := AlgebraicClosure ℚ

/-- The elliptic curve y^2 = x^3 + 3*x over the algebraic numbers. -/
def E : Affine K := ⟨0, 0, 0, 3, 0⟩

theorem discriminant : E.Δ = -1728 := by
  norm_num [E, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

instance elliptic : E.IsElliptic := by
  rw [isElliptic_iff, discriminant, isUnit_iff_ne_zero]
  norm_num

abbrev Pt := E.Point

lemma coord {x y : K} (h : E.Nonsingular x y) : y^2 = x^3 + 3*x := by
  simpa [equation_iff, E] using h.1

/-- A rational point already in the formal neighbourhood at 2. -/
def P : Pt := Point.some (1/4) (7/8) (by
  rw [← equation_iff_nonsingular, equation_iff]
  norm_num [E])

def Q (i : K) (hi : i ^ 2 = -1) : Pt :=
  Point.some (-(1/4)) (i * (7/8)) (by
    rw [← equation_iff_nonsingular, equation_iff]
    norm_num [E, mul_pow, hi])

def r : Pt → K
  | .zero => 0
  | .some x _ _ => x⁻¹

def t : Pt → K
  | .zero => 0
  | .some x y _ => -x / y

private def X2 (x y : K) := (x^2 - 3)^2 / (4 * y^2)
private def Y2 (x y : K) := (x^2 - 3) * (x^4 + 18*x^2 + 9) / (8 * y^3)

private lemma doubled {x y : K} (h : E.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h' : E.Nonsingular (X2 x y) (Y2 x y),
      Point.some x y h + Point.some x y h = Point.some _ _ h' := by
  have hny : y ≠ E.negY x y := by
    simp only [E, negY, zero_mul, sub_zero]
    intro he
    apply hy
    linear_combination (norm := ring) (1/2 : K) * he
  have hx : E.addX x x (E.slope x x y y) = X2 x y := by
    rw [slope_of_Y_ne rfl hny]
    simp [E, addX, negY, X2, ← two_mul]
    field_simp
    linear_combination (norm := ring) -32 * x * coord h
  have hyy : E.addY x x y (E.slope x x y y) = Y2 x y := by
    unfold addY negAddY
    rw [hx, slope_of_Y_ne rfl hny]
    simp [E, negY, Y2, X2, ← two_mul]
    field_simp
    linear_combination (-64*y^2 + 32*x^3 - 96*x) * coord h
  have hz := Point.add_self_of_Y_ne (h₁ := h) hny
  generalize_proofs hproof at hz
  revert hz hproof
  rw [hx, hyy]
  exact fun a b => ⟨a, b⟩

/-- Duplication in the inverse x-coordinate. -/
def stepR {F : Type*} [Field F] (z : F) : F :=
  (2 : F)^2 * z * (1 + 3*z^2) / (1 - 3*z^2)^2

/-- Multiplicative correction to the linearization in t = -x/y. -/
def corr {F : Type*} [Field F] (z : F) : F :=
  (1 - 9*z^4) / (1 + 18*z^2 + 9*z^4)

private lemma inv_X2 {x y : K} (hx : x ≠ 0) (h : y^2 = x^3+3*x) :
    (X2 x y)⁻¹ = stepR x⁻¹ := by
  have d : 1 - 3*(x⁻¹)^2 = (x^2 - 3) / x^2 := by field_simp
  rw [X2, inv_div, h, stepR, d, div_pow, div_div_eq_mul_div]
  congr 1
  field_simp
  ring

private lemma ratio_XY {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (h : y^2 = x^3+3*x) :
    -X2 x y / Y2 x y = 2 * (-x/y) * corr x⁻¹ := by
  have d : 1 + 18*(x⁻¹)^2 + 9*(x⁻¹)^4 = (x^4 + 18*x^2 + 9) / x^4 := by
    field_simp
  rw [corr, d, div_div_eq_mul_div, X2, Y2]
  by_cases hu : x^2 - 3 = 0
  · have hv : x^4 = 9 := by rw [show x^4 = (x^2)^2 by ring, sub_eq_zero.mp hu]; norm_num
    simp [hu, inv_pow, hv]
  by_cases hv : x^4 + 18*x^2 + 9 = 0
  · simp [hv]
  field_simp
  ring_nf
  rw [h]
  ring

theorem duplicate (A : Pt) :
    r (A + A) = stepR (r A) ∧ t (A + A) = 2 * t A * corr (r A) := by
  cases A with
  | zero => simp [Point.zero_def.symm, r, t, stepR]
  | some x y h =>
    have hc := coord h
    by_cases hy : y = 0
    · have hny : y = E.negY x y := by simp [hy, E, negY]
      rw [Point.add_self_of_Y_eq hny]
      change r .zero = _ ∧ t .zero = _
      by_cases hx : x = 0
      · simp [hx, t, r, stepR]
      have hh : 1 + 3*(x⁻¹)^2 = 0 := by
        field_simp
        rw [hy] at hc
        have h0 : x * (x^2 + 3) = 0 := by linear_combination -hc
        simpa using (mul_eq_zero.mp h0).resolve_left hx
      rw [inv_pow] at hh
      simp [r, t, stepR, hy, hh]
    have hx : x ≠ 0 := by
      intro hz
      simp [hz, hy] at hc
    obtain ⟨h', hd⟩ := doubled h hy
    rw [hd]
    exact ⟨inv_X2 hx hc, ratio_XY hx hy hc⟩

abbrev C := ℂ_[2]

theorem two_norm : ‖(2 : C)‖ = 1/2 := by
  have h := PadicComplex.norm_extends' 2 (2 : ℚ_[2])
  rw [show ‖(2 : ℚ_[2])‖ = 1/2 by simpa using (Padic.norm_p (p := 2))] at h
  rw [map_ofNat, show ((↑(2 : PadicAlgCl 2)) : C) = 2 by rw [PadicComplex.coe_eq, map_ofNat]] at h
  exact h

private theorem one_plus {z : C} (hz : ‖z‖ < 1) : ‖1 + z‖ = 1 := by
  have h : ‖z‖ < ‖(1 : C)‖ := by simpa using hz
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, norm_one]

private theorem coeff {z : C} (hz : ‖z‖ < 1) (a n : ℕ) (hn : 0 < n) :
    ‖(a : C) * z^n‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_pow]
  apply le_trans (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one C a)
    (pow_nonneg (norm_nonneg z) n))
  simp only [_root_.one_mul]
  exact pow_le_of_le_one (norm_nonneg z) hz.le hn.ne'

theorem estimates {z : C} (hz : ‖z‖ < 1) :
    ‖stepR z‖ = (1/4) * ‖z‖ ∧ ‖corr z‖ = 1 ∧ ‖1 - corr z‖ ≤ ‖z‖ := by
  have h3 : ‖(3 : C) * z^2‖ ≤ ‖z‖ := by simpa using coeff hz 3 2 (by decide)
  have h9 : ‖(9 : C) * z^4‖ ≤ ‖z‖ := by simpa using coeff hz 9 4 (by decide)
  have h18 : ‖(18 : C) * z^2‖ ≤ ‖z‖ := by simpa using coeff hz 18 2 (by decide)
  have hab : ‖(18 : C)*z^2 + 9*z^4‖ ≤ ‖z‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h18 h9)
  have hden : ‖1 + 18*z^2 + 9*z^4‖ = 1 := by
    simp only [_root_.add_assoc]
    exact one_plus (lt_of_le_of_lt hab hz)
  have hm {y : C} (hy : ‖y‖ ≤ ‖z‖) : ‖1 - y‖ = 1 := by
    rw [sub_eq_add_neg]
    apply one_plus
    rw [norm_neg]
    exact lt_of_le_of_lt hy hz
  refine ⟨?_, ?_, ?_⟩
  · rw [stepR, norm_div, norm_mul, norm_mul, norm_pow, two_norm, norm_pow,
      hm h3, one_plus (lt_of_le_of_lt h3 hz)]
    ring
  · rw [corr, norm_div, hm h9, hden, div_one]
  · have hd : 1 + 18*z^2 + 9*z^4 ≠ 0 := norm_ne_zero_iff.mp (by rw [hden]; norm_num)
    have eq : 1 - corr z = ((18*z^2 + 9*z^4) + 9*z^4) / (1 + 18*z^2 + 9*z^4) := by
      unfold corr
      rw [one_sub_div hd]
      congr 1
      ring
    rw [eq, norm_div, hden, div_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hab h9)

/-- Values on the actual successive doubles in the elliptic-curve group. -/
def R (σ : K →ₐ[ℚ] C) (A : Pt) (n : ℕ) := σ (r ((2^n : ℕ) • A))

def T (σ : K →ₐ[ℚ] C) (A : Pt) (n : ℕ) := σ (t ((2^n : ℕ) • A))

def U (σ : K →ₐ[ℚ] C) (A : Pt) (n : ℕ) := T σ A n / 2^n

variable (σ : K →ₐ[ℚ] C)

lemma R_succ (A : Pt) (n : ℕ) : R σ A (n+1) = stepR (R σ A n) := by
  unfold R
  rw [pow_succ', mul_smul, two_smul, (duplicate _).1]
  simp [stepR, map_ofNat]

lemma U_succ (A : Pt) (n : ℕ) : U σ A (n+1) = U σ A n * corr (R σ A n) := by
  unfold U T R
  rw [pow_succ' (2 : ℕ), mul_smul, two_smul, (duplicate _).2, pow_succ]
  have h : ∀ z : K, σ (corr z) = corr (σ z) := by intro z; simp [corr, map_ofNat]
  rw [map_mul, map_mul, map_ofNat, h]
  field_simp

lemma R_zero : R σ P 0 = 4 := by norm_num [R, P, r, map_ofNat]

lemma R_norm (n : ℕ) : ‖R σ P n‖ = (1/4 : ℝ)^(n+1) := by
  induction n with
  | zero =>
    rw [R_zero, show (4:C) = 2^2 by norm_num, norm_pow, two_norm]
    norm_num
  | succ n ih =>
    have h : ‖R σ P n‖ < 1 := by
      rw [ih]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rw [R_succ, (estimates h).1, ih, pow_succ' (1/4 : ℝ) (n+1)]

lemma R_small (n : ℕ) : ‖R σ P n‖ < 1 := by
  rw [R_norm]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

lemma U_norm (n : ℕ) : ‖U σ P n‖ = ‖U σ P 0‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [U_succ, norm_mul, (estimates (R_small σ n)).2.1, mul_one, ih]

theorem U_converges : ∃ u : C, Tendsto (U σ P) atTop (𝓝 u) ∧ u ≠ 0 := by
  have hc : CauchySeq (U σ P) := by
    apply cauchySeq_of_le_geometric (1/4) (‖U σ P 0‖ * (1/4)) (by norm_num)
    intro n
    rw [dist_eq_norm, U_succ, ← mul_one_sub, norm_mul, U_norm, mul_assoc, ← pow_succ',
      ← R_norm]
    exact mul_le_mul_of_nonneg_left (estimates (R_small σ n)).2.2 (norm_nonneg _)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u, hu, ?_⟩
  have hnorm : ‖u‖ = ‖U σ P 0‖ := by
    apply tendsto_nhds_unique hu.norm
    simp only [U_norm]
    exact tendsto_const_nhds
  apply norm_ne_zero_iff.mp
  rw [hnorm, norm_ne_zero_iff]
  norm_num [U, T, P, t, map_ofNat]

include σ in
theorem P_infinite : ¬ IsOfFinAddOrder P := by
  have ha : StrictAnti (fun n => ‖R σ P n‖) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    simp only [R_norm]
    rw [pow_succ (1/4 : ℝ) (n+1)]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  have hinj : Function.Injective (fun n : ℕ => (2^n : ℕ) • P) := by
    intro n m he
    exact ha.injective (congrArg (fun B => ‖σ (r B)‖) he)
  intro h
  apply (Set.infinite_range_of_injective hinj) (h.finite_multiples.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact (AddSubmonoid.mem_multiples_iff _ _).mpr ⟨2^n, rfl⟩

include σ in
/-- Eliminating the second point gives (m²+n²)P=0. -/
theorem independent (B : Pt) :
    LinearIndependent ℤ ![(P, B), (B, -P)] := by
  apply LinearIndependent.pair_iff.mpr
  intro m n h
  have h1 : m • P + n • B = 0 := congrArg Prod.fst h
  have h2 : m • B + n • (-P) = 0 := congrArg Prod.snd h
  have hz : (m^2 + n^2) • P = 0 := by
    calc
      _ = m • (m • P + n • B) - n • (m • B + n • (-P)) := by
        simp only [add_zsmul, zsmul_add, zsmul_neg, ← mul_zsmul, pow_two, mul_comm n m]
        abel
      _ = 0 := by rw [h1, h2, zsmul_zero, zsmul_zero, sub_zero]
  have he : m^2 + n^2 = 0 := by
    by_contra he
    exact P_infinite σ (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨_, he, hz⟩)
  simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg m) (sq_nonneg n)).mp he

lemma R_Q (i : K) (hi : i^2 = -1) (n : ℕ) : R σ (Q i hi) n = -R σ P n := by
  induction n with
  | zero => simp [R, Q, P, r]
  | succ n ih =>
    rw [R_succ, R_succ, ih]
    simp [stepR, neg_div]

lemma U_Q (i : K) (hi : i^2 = -1) (n : ℕ) : U σ (Q i hi) n = σ i * U σ P n := by
  induction n with
  | zero =>
    have h : t (Q i hi) = i * t P := by
      have hn : i ≠ 0 := by intro he; simp [he] at hi
      simp only [Q, P, t]
      field_simp
      linear_combination hi
    simp [U, T, h]
  | succ n ih =>
    rw [U_succ, U_succ, R_Q, ih, mul_assoc]
    simp [corr, show (-R σ P n)^4 = (R σ P n)^4 by ring]

lemma neg_t (A : Pt) : t (-A) = -t A := by
  cases A with
  | zero => change (0 : K) = -0; exact neg_zero.symm
  | some x y h => rw [Point.neg_some]; simp [t, E, negY, neg_div, div_neg]

lemma U_neg (A : Pt) (n : ℕ) : U σ (-A) n = -U σ A n := by
  unfold U T
  rw [← natCast_zsmul, zsmul_neg, natCast_zsmul, neg_t, map_neg, neg_div]

/-- The completed field is used only to take limits. The limit for P is rational
over the local field, since all of its approximants lie there. -/
theorem rational_limit : ∃ v : ℚ_[2],
    Tendsto (U σ P) atTop (𝓝 (algebraMap ℚ_[2] C v)) ∧ v ≠ 0 := by
  let j := algebraMap ℚ_[2] C
  have hj : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact PadicComplex.norm_extends' 2 _
  have mem (n : ℕ) : ∃ x y : ℚ_[2], j x = R σ P n ∧ j y = U σ P n := by
    induction n with
    | zero =>
      refine ⟨4, -(1/4)/(7/8), ?_, ?_⟩
      · rw [R_zero, map_ofNat]
      · norm_num [U, T, t, P, map_ofNat]
    | succ n ih =>
      obtain ⟨x, y, hx, hy⟩ := ih
      refine ⟨stepR x, y * corr x, ?_, ?_⟩
      · rw [R_succ, ← hx]
        simp [stepR, map_ofNat]
      · rw [U_succ, ← hx, ← hy]
        simp [corr, map_ofNat]
  obtain ⟨u, hu, hn⟩ := U_converges σ
  have hin : u ∈ Set.range j := by
    apply hj.isClosedEmbedding.isClosed_range.mem_of_tendsto hu
    apply Eventually.of_forall
    intro n
    obtain ⟨_, y, _, hy⟩ := mem n
    exact ⟨y, hy⟩
  obtain ⟨v, rfl⟩ := hin
  exact ⟨v, hu, (map_ne_zero j).mp hn⟩

lemma R_tendsto : Tendsto (R σ P) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [R_norm, pow_succ]
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1)).mul_const (1/4 : ℝ)

abbrev L := PadicAlgCl 2
abbrev inc : L →+* C := algebraMap L C

/-- An algebraic embedding followed by the canonical completion map. -/
def embed (ι : K →ₐ[ℚ] L) : K →ₐ[ℚ] C where
  toRingHom := inc.comp ι.toRingHom
  commutes' a := by simp [inc]

def HasLog (ι : K →ₐ[ℚ] L) (A : Pt) (z : L) : Prop :=
  Tendsto (R (embed ι) A) atTop (𝓝 0) ∧
  Tendsto (U (embed ι) A) atTop (𝓝 (inc z)) ∧ z ≠ 0

/-- The first-order normalization of the elliptic logarithm at infinity.
The two small coordinates in the chart are -t and -r*t. -/
def Normalized (ι : K →ₐ[ℚ] L) (f : Pt →+ L) : Prop :=
  ∀ a : ℕ → Pt, Tendsto (fun n => embed ι (r (a n))) atTop (𝓝 0) →
    Tendsto (fun n => embed ι (t (a n))) atTop (𝓝 0) →
    (∀ᶠ n in atTop, embed ι (t (a n)) ≠ 0) →
    Tendsto (fun n => inc (f (a n)) / embed ι (t (a n))) atTop (𝓝 1)

variable {ι : K →ₐ[ℚ] L} {z : L} {A : Pt}

theorem HasLog.small (h : HasLog ι A z) :
    Tendsto (T (embed ι) A) atTop (𝓝 0) := by
  have h2 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(2 : C)‖ < 1 by rw [two_norm]; norm_num)
  have hu := h.2.1.mul h2
  rw [mul_zero] at hu
  apply hu.congr'
  exact Eventually.of_forall fun n => div_mul_cancel₀ _ (pow_ne_zero n (by norm_num : (2:C) ≠ 0))

theorem HasLog.unique (h : HasLog ι A z) {f : Pt →+ L} (hf : Normalized ι f) :
    f A = z := by
  have hn : ∀ᶠ n in atTop, T (embed ι) A n ≠ 0 := by
    filter_upwards [h.2.1.eventually_ne ((map_ne_zero inc).mpr h.2.2)] with n hn
    intro ht
    apply hn
    rw [U, ht, zero_div]
  have hv := (hf (fun n => (2^n : ℕ) • A) h.1 h.small hn).mul h.2.1
  rw [one_mul] at hv
  have ht : Tendsto (fun _ : ℕ => inc (f A)) atTop (𝓝 (inc z)) := by
    apply hv.congr'
    filter_upwards [hn] with n hne
    change inc (f ((2^n : ℕ) • A)) / T (embed ι) A n * (T (embed ι) A n / 2^n) = _
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_ofNat]
    field_simp
  exact inc.injective (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The base logarithm has values in the image of Q₂ in its algebraic closure. -/
theorem P_hasLog (ι : K →ₐ[ℚ] L) : ∃ v : L, HasLog ι P v := by
  obtain ⟨v, hv, hn⟩ := rational_limit (embed ι)
  refine ⟨algebraMap ℚ_[2] L v, R_tendsto _, ?_, (map_ne_zero _).mpr hn⟩
  rw [IsScalarTower.algebraMap_apply ℚ_[2] L C] at hv
  exact hv

theorem HasLog.companion (h : HasLog ι P z) (i : K) (hi : i^2 = -1) :
    HasLog ι (Q i hi) (ι i * z) := by
  have hi0 : i ≠ 0 := by intro he; simp [he] at hi
  refine ⟨?_, ?_, mul_ne_zero ((map_ne_zero ι).mpr hi0) h.2.2⟩
  · have ht := h.1.neg
    rw [neg_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => (R_Q _ i hi n).symm)
  · rw [map_mul]
    exact (h.2.1.const_mul (inc (ι i))).congr'
      (Eventually.of_forall fun n => (U_Q _ i hi n).symm)

theorem HasLog.opposite (h : HasLog ι P z) : HasLog ι (-P) (-z) := by
  refine ⟨?_, ?_, neg_ne_zero.mpr h.2.2⟩
  · apply h.1.congr'
    apply Eventually.of_forall
    intro n
    unfold R
    rw [← natCast_zsmul (-P), zsmul_neg, natCast_zsmul]
    cases (2^n : ℕ) • P <;> rfl
  · rw [map_neg]
    exact h.2.1.neg.congr' (Eventually.of_forall fun n => (U_neg _ P n).symm)

def data (i : K) (hi : i^2 = -1) : Fin 2 → Pt × Pt :=
  ![(P, Q i hi), (Q i hi, -P)]

def productMatrix (f : Pt → L) (x : Fin 2 → Pt × Pt) : Matrix (Fin 2) (Fin 2) L :=
  Matrix.of fun a j => if a = 0 then f (x j).1 else f (x j).2

def HasLogMatrix (ι : K →ₐ[ℚ] L) (x : Fin 2 → Pt × Pt) (M : Matrix (Fin 2) (Fin 2) L) : Prop :=
  ∀ j, HasLog ι (x j).1 (M 0 j) ∧ HasLog ι (x j).2 (M 1 j)

theorem HasLogMatrix.eq {x : Fin 2 → Pt × Pt} {M : Matrix (Fin 2) (Fin 2) L}
    (h : HasLogMatrix ι x M) {f : Pt →+ L} (hf : Normalized ι f) :
    productMatrix f x = M := by
  apply Matrix.ext_iff.mp
  rw [Fin.forall_fin_two]
  exact ⟨fun j => (h j).1.unique hf, fun j => (h j).2.unique hf⟩

/-- No assumptions on a rank, an analytic subgroup theorem or a nonzero period.
Every entry is certified by a convergent sequence of algebraic point coordinates. -/
theorem dyadic_pair (ι : K →ₐ[ℚ] L) (i : K) (hi : i^2 = -1) :
    LinearIndependent ℤ (data i hi) ∧
    ∃ M : Matrix (Fin 2) (Fin 2) L, HasLogMatrix ι (data i hi) M ∧
      M.rank = 1 ∧ structuralRank ℚ M = 2 ∧
      ∀ f : Pt →+ L, Normalized ι f → productMatrix f (data i hi) = M := by
  obtain ⟨v, hv⟩ := P_hasLog ι
  have hi' : ι i * ι i = -1 := by rw [← map_mul, ← pow_two, hi, map_neg, map_one]
  have hlog : HasLogMatrix ι (data i hi) (graph (ι i) v) := by
    unfold HasLogMatrix
    rw [Fin.forall_fin_two]
    exact ⟨⟨hv, hv.companion i hi⟩, ⟨hv.companion i hi, hv.opposite⟩⟩
  exact ⟨independent (embed ι) _, _, hlog, graph_ordinary hi' hv.2.2,
    graph_structural hi' hv.2.2, fun _ hf => hlog.eq hf⟩

/-- A closed existential statement over the algebraic numbers at the prime 2. -/
theorem counterexample :
    E.IsElliptic ∧ ∃ (ι : K →ₐ[ℚ] L) (x : Fin 2 → Pt × Pt)
      (M : Matrix (Fin 2) (Fin 2) L),
      LinearIndependent ℤ x ∧ HasLogMatrix ι x M ∧
      M.rank = 1 ∧ structuralRank ℚ M = 2 ∧
      ∀ f : Pt →+ L, Normalized ι f → productMatrix f x = M := by
  let : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  let ι : K →ₐ[ℚ] L := IsAlgClosed.lift
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  obtain ⟨hx, M, hm⟩ := dyadic_pair ι i hi
  exact ⟨elliptic, ι, data i hi, M, hx, hm⟩


/-- Rational coefficient matrices of the formal graph pencil. -/
def graphCoeffs : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, 0; 0, -1], !![0, 1; 1, 0]]

lemma graph_basis {j v : L} (hj : j * j = -1) (hv : v ≠ 0) :
    LinearIndependent ℚ ![v, j * v] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have he : ((a : L) + (b : L) * j) = 0 := by
    apply (mul_eq_zero.mp (show ((a : L) + (b : L) * j) * v = 0 from ?_)).resolve_right hv
    simpa only [Rat.smul_def, add_mul, mul_assoc] using h
  have hq : a ^ 2 + b ^ 2 = 0 := by
    apply Rat.cast_injective (α := L)
    rw [Rat.cast_add, Rat.cast_pow, Rat.cast_pow, Rat.cast_zero]
    calc
      _ = (a : L) ^ 2 - (b : L) ^ 2 * (j * j) := by rw [hj]; ring
      _ = ((a : L) + (b : L) * j) * ((a : L) - (b : L) * j) := by ring
      _ = 0 := by rw [he, zero_mul]
  simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp hq

theorem graph_pencil (j v : L) : graph j v = pencil graphCoeffs ![v, j*v] := by
  apply Matrix.ext_iff.mp
  simp [Fin.forall_fin_two, graph, graphCoeffs, pencil, Fin.sum_univ_two, Rat.smul_def]

/-- A direct instance with a specified rational entry basis and the literal
rank over the rational function field in two variables. -/
theorem function_field_counterexample :
    ∃ (ι : K →ₐ[ℚ] L) (x : Fin 2 → Pt × Pt) (β : Fin 2 → L),
      LinearIndependent ℤ x ∧ LinearIndependent ℚ β ∧
      HasLogMatrix ι x (pencil graphCoeffs β) ∧
      (pencil graphCoeffs β).rank = 1 ∧ genericRank graphCoeffs = 2 := by
  let : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  let ι : K →ₐ[ℚ] L := IsAlgClosed.lift
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  obtain ⟨v, hv⟩ := P_hasLog ι
  have hj : ι i * ι i = -1 := by rw [← map_mul, ← pow_two, hi, map_neg, map_one]
  have hb := graph_basis hj hv.2.2
  refine ⟨ι, data i hi, ![v, ι i * v], independent (embed ι) _, hb, ?_⟩
  rw [← bsw_equivalence (F := ℚ) graphCoeffs _ hb, ← graph_pencil]
  refine ⟨?_, graph_counterexample hj hv.2.2⟩
  unfold HasLogMatrix
  rw [Fin.forall_fin_two]
  exact ⟨⟨hv, hv.companion i hi⟩, ⟨hv.companion i hi, hv.opposite⟩⟩

end OrbitRanks.DyadicCurve
end
