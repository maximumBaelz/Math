import Mathlib

/-!
# Lemma 4. Comparison in the Brauer group

The only inputs from class field theory are isolated in `Reciprocity` and
`LocalTheory`. The cyclotomic ideal calculations, the comparison in ℚ/ℤ,
the last place argument and preservation of Brauer equivalence through
scalar extension are proved here. The algebras use Mathlib's `CSA` and
`IsBrauerEquivalent`. No group law on `BrauerGroup` is required.
-/

set_option autoImplicit false

open NumberField NumberField.IsCMField Ideal IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped Pointwise
namespace NumberFieldES.Brauer

variable {n p f : ℕ}

theorem residue_neg_one (hd : n ∣ p ^ f + 1) : (p : ZMod n) ^ f = -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h
  exact eq_neg_of_add_eq_zero_left h

/-- In any modulus greater than two, a power equal to minus one determines
the exact residue of the exponent modulo the order. -/
theorem residue_order (hn : 2 < n) (hd : n ∣ p ^ f + 1) :
    ∃ h : ℕ, 0 < h ∧ orderOf (p : ZMod n) = 2 * h ∧ f % (2 * h) = h := by
  let a : ZMod n := p
  have he : a ^ f = -1 := residue_neg_one hd
  have hn1 : (-1 : ZMod n) ≠ 1 := by
    intro e
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp e
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hn) ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  have hf : f ≠ 0 := by
    intro e
    rw [e, pow_zero] at he
    exact hn1 he.symm
  have hpos : 0 < orderOf a := IsOfFinOrder.orderOf_pos <|
    isOfFinOrder_iff_pow_eq_one.mpr ⟨f * 2, by omega, by rw [pow_mul, he]; norm_num⟩
  let h := f % orderOf a
  have ha : a ^ h = -1 := (pow_mod_orderOf _ _).trans he
  have hne : h ≠ 0 := by
    intro e
    rw [e, pow_zero] at ha
    exact hn1 ha.symm
  have heq : 2 * h = orderOf a := by
    apply Nat.eq_of_dvd_of_lt_two_mul (by omega)
    · apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm, pow_mul, ha]
      norm_num
    · exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt f hpos) (by decide)
  exact ⟨h, Nat.pos_of_ne_zero hne, heq.symm, by rw [heq]⟩

section Cyclotomic
variable (L : Type) [Field L] [NumberField L]
local notation3 "T" => maximalRealSubfield L
variable [NeZero n] [IsCyclotomicExtension {n} ℚ L]

/-- In the cyclotomic Galois group the CM involution has exponent minus one. -/
theorem conjugation_exponent [IsCMField L] :
    ((galEquivZMod n L ((complexConj L).restrictScalars ℚ) : (ZMod n)ˣ) : ZMod n) = -1 := by
  let ζ := zeta n ℚ L
  have hζ : IsPrimitiveRoot ζ n := zeta_spec n ℚ L
  let φ : L →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hc : complexConj L ζ = ζ⁻¹ := by
    apply φ.injective
    rw [complexEmbedding_complexConj, map_inv₀,
      Complex.inv_eq_conj ((hζ.map_of_injective φ.injective).norm'_eq_one (NeZero.ne n))]
  let σ := (complexConj L).restrictScalars ℚ
  have hpow : ζ ^ ((galEquivZMod n L σ).val.val + 1) = 1 := by
    rw [pow_succ, ← galEquivZMod_apply_of_pow_eq n L σ hζ.pow_eq_one]
    change complexConj L ζ * ζ = 1
    rw [hc, inv_mul_cancel₀ (hζ.ne_zero (NeZero.ne n))]
  have h := (ZMod.natCast_eq_zero_iff _ _).2 ((hζ.pow_eq_one_iff_dvd _).1 hpow)
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h
  exact eq_neg_of_add_eq_zero_left h

set_option maxHeartbeats 800000 in
/-- A prime whose residue powers contain minus one is fixed by CM conjugation. -/
theorem conjugation_stabilizes [IsCMField L] [hp : Fact p.Prime]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})]
    (hn : ¬ p ∣ n) (hd : n ∣ p ^ f + 1) :
    complexConj L ∈ MulAction.stabilizer Gal(L/T) P := by
  let σ := (complexConj L).restrictScalars ℚ
  have hcop := hp.out.coprime_iff_not_dvd.2 hn
  have hσ : galEquivZMod n L σ = (ZMod.unitOfCoprime p hcop) ^ f := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, residue_neg_one hd]
    exact conjugation_exponent L
  have hmem : galEquivZMod n L σ ∈
      (galEquivZMod n L).mapSubgroup (MulAction.stabilizer Gal(L/ℚ) P) := by
    rw [galEquivZMod_stabilizer n L p P hcop, hσ]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  obtain ⟨τ, hτ, he⟩ := hmem
  have e : τ = σ := (galEquivZMod n L).injective he
  subst τ
  exact hτ

set_option maxHeartbeats 800000 in
/-- In the same case the residue extension L/T has degree two. -/
theorem relative_inertia (hbig : 2 < n) [Fact p.Prime]
    (w : Ideal (𝓞 T)) [w.IsMaximal] [w.LiesOver (span {(p : ℤ)})]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver w]
    (hn : ¬ p ∣ n) (hd : n ∣ p ^ f + 1) :
    P.inertiaDeg (𝓞 T) = 2 := by
  have : IsCMField L := isCMField L (S := {n}) ⟨n, rfl, hbig⟩
  have : P.LiesOver (span {(p : ℤ)}) := LiesOver.trans P w _
  have hstab : MulAction.stabilizer Gal(L/T) P = ⊤ := by
    apply top_unique
    rw [← zpowers_complexConj_eq_top, Subgroup.zpowers_le]
    exact conjugation_stabilizes L P hn hd
  have hcard := Ideal.card_stabilizer_eq (G := Gal(L/T)) w P
  rw [hstab, Subgroup.card_top, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two,
      ramificationIdxIn_eq_ramificationIdx w P Gal(L/T),
      inertiaDegIn_eq_inertiaDeg w P Gal(L/T)] at hcard
  have hr := ramificationIdx_eq_of_not_dvd p L P hn
  rw [ramificationIdx_tower w P] at hr
  have hu : P.ramificationIdx (𝓞 T) = 1 :=
    Nat.eq_one_of_dvd_one ⟨w.ramificationIdx ℤ, by rw [mul_comm]; exact hr.symm⟩
  rw [hu, one_mul] at hcard
  exact hcard.symm

/-- Both ramification indices in the tower are one off the conductor. -/
theorem unramified [Fact p.Prime]
    (w : Ideal (𝓞 T)) [w.IsMaximal] [w.LiesOver (span {(p : ℤ)})]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver w]
    (hn : ¬ p ∣ n) :
    w.ramificationIdx ℤ = 1 ∧ P.ramificationIdx (𝓞 T) = 1 := by
  have : P.LiesOver (span {(p : ℤ)}) := LiesOver.trans P w _
  have hr := ramificationIdx_eq_of_not_dvd p L P hn
  rw [ramificationIdx_tower w P] at hr
  exact ⟨Nat.eq_one_of_dvd_one ⟨_, hr.symm⟩,
    Nat.eq_one_of_dvd_one ⟨w.ramificationIdx ℤ, by rw [mul_comm]; exact hr.symm⟩⟩

/-- The absolute local degree of T is one half of the residue order. -/
theorem real_subfield_degree (hbig : 2 < n) [Fact p.Prime]
    (w : Ideal (𝓞 T)) [w.IsMaximal] [w.LiesOver (span {(p : ℤ)})]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver w]
    (hn : ¬ p ∣ n) (hd : n ∣ p ^ f + 1) :
    ∃ h : ℕ, 0 < h ∧ orderOf (p : ZMod n) = 2 * h ∧ f % (2 * h) = h ∧
      w.ramificationIdx ℤ * w.inertiaDeg ℤ = h ∧
      P.ramificationIdx (𝓞 T) = 1 ∧ P.inertiaDeg (𝓞 T) = 2 := by
  have : P.LiesOver (span {(p : ℤ)}) := LiesOver.trans P w _
  obtain ⟨h, hpos, ho, hm⟩ := residue_order hbig hd
  have hu := unramified L w P hn
  have hi := relative_inertia L hbig w P hn hd
  refine ⟨h, hpos, ho, hm, ?_, hu.2, hi⟩
  have he := inertiaDeg_eq_of_not_dvd p L P hn
  rw [inertiaDeg_tower w P, hi, ho] at he
  rw [hu.1, one_mul]
  omega

end Cyclotomic

open IsDedekindDomain

/-- Finite places, with their associated rational residue characteristic. -/
abbrev FinitePlace (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)

noncomputable def residuePrime {F : Type} [Field F] [NumberField F] (v : FinitePlace F) : ℕ :=
  absNorm (under ℤ v.asIdeal)

theorem residuePrime_prime {F : Type} [Field F] [NumberField F]
    (v : FinitePlace F) : (residuePrime v).Prime := by
  let : NeZero v.asIdeal := ⟨v.ne_bot⟩
  exact Nat.absNorm_under_prime v.asIdeal

theorem residuePrime_liesOver {F : Type} [Field F] [NumberField F]
    (v : FinitePlace F) : v.asIdeal.LiesOver (span {(residuePrime v : ℤ)}) :=
  Int.liesOver_span_absNorm v.asIdeal

section Exceptional
variable (L : Type) [Field L] [NumberField L]
local notation3 "T" => maximalRealSubfield L

/-- Existence and uniqueness of the place over the conductor prime
descend from the full cyclotomic field by lying over. -/
theorem unique_conductor_place {r k : ℕ} [Fact r.Prime]
    [IsCyclotomicExtension {r ^ (k + 1)} ℚ L] :
    ∃! w : FinitePlace T, w.asIdeal.LiesOver (span {(r : ℤ)}) := by
  obtain ⟨w, hw, hwr⟩ := exists_maximal_ideal_liesOver_of_isIntegral
    (span {(r : ℤ)}) (S := 𝓞 T)
  refine ⟨⟨w, hw.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int w⟩, hwr, ?_⟩
  intro v hv
  obtain ⟨P, hP, hPw⟩ := exists_maximal_ideal_liesOver_of_isIntegral w (S := 𝓞 L)
  obtain ⟨Q, hQ, hQv⟩ := exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S := 𝓞 L)
  have : P.LiesOver (span {(r : ℤ)}) := LiesOver.trans P w _
  have : Q.LiesOver (span {(r : ℤ)}) := LiesOver.trans Q v.asIdeal _
  have hζ := zeta_spec (r ^ (k + 1)) ℚ L
  have he : Q = P := (eq_span_zeta_sub_one_of_liesOver r k L hζ Q).trans
    (eq_span_zeta_sub_one_of_liesOver r k L hζ P).symm
  apply HeightOneSpectrum.ext
  change v.asIdeal = w
  rw [Ideal.over_def Q v.asIdeal, Ideal.over_def P w, he]

/-- For the moduli of Lemma 4, at most one finite place lies above a
rational prime dividing the modulus. This includes the modulus four. -/
theorem exceptional_place [IsCyclotomicExtension {n} ℚ L] (hs : n.Prime ∨ n = 4) :
    ∃ w : FinitePlace T, ∀ v : FinitePlace T, residuePrime v ∣ n → v = w := by
  obtain ⟨r, k, hr, he⟩ : ∃ r k : ℕ, r.Prime ∧ n = r ^ (k + 1) := by
    rcases hs with h | h
    · exact ⟨n, 0, h, by simp⟩
    · exact ⟨2, 1, Nat.prime_two, h⟩
  subst n
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨w, _, hw⟩ := unique_conductor_place (r := r) (k := k) L
  refine ⟨w, fun v hv => hw v ?_⟩
  have hp := residuePrime_prime v
  have hvr := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hv)
  rw [← hvr]
  exact residuePrime_liesOver v

end Exceptional
end NumberFieldES.Brauer

open NumberField Ideal
open scoped TensorProduct
namespace NumberFieldES.Brauer
noncomputable section

section Restriction

variable {K F E : Type} [Field K] [Field F] [Field E]

/-- Tensoring a matrix algebra with a field extends the coefficients of every entry.
One-dimensional matrices on the field side suffice in the Kronecker equivalence. -/
def matrix_extension (F E A : Type) [Field F] [Field E] [Algebra F E] [Ring A]
    [Algebra F A] (n : ℕ) :
    E ⊗[F] Matrix (Fin n) (Fin n) A ≃ₐ[E] Matrix (Fin n) (Fin n) (E ⊗[F] A) :=
  (Algebra.TensorProduct.congr
      (Matrix.uniqueAlgEquiv (m := Unit) (R := E) (A := E)).symm
      (AlgEquiv.refl : Matrix (Fin n) (Fin n) A ≃ₐ[F] Matrix (Fin n) (Fin n) A)).trans <|
    (Matrix.kroneckerTMulAlgEquiv Unit (Fin n) F E E A).trans <|
      Matrix.reindexAlgEquiv E _ (Equiv.uniqueProd (Fin n) Unit)

/-- Scalar extension of a stable matrix equivalence. -/
theorem restrict_equivalence [Algebra F E] {B H : CSA.{0,0} F} {C R : CSA.{0,0} E}
    (eC : (E ⊗[F] B) ≃ₐ[E] C) (eR : (E ⊗[F] H) ≃ₐ[E] R)
    (h : IsBrauerEquivalent B H) : IsBrauerEquivalent C R := by
  obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
  refine ⟨n, m, hn, hm, ⟨?_⟩⟩
  exact (eC.symm.mapMatrix (m := Fin n)).trans <|
    (matrix_extension F E B n).symm.trans <|
      (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans <|
        (matrix_extension F E H m).trans <| eR.mapMatrix (m := Fin m)

/-- Compatibility of two successive scalar extensions, allowing a noncommutative algebra. -/
def extend_twice (K F E A : Type) [Field K] [Field F] [Field E] [Algebra K F]
    [Algebra K E] [Algebra F E] [IsScalarTower K F E] [Ring A] [Algebra K A] :
    (E ⊗[F] (F ⊗[K] A)) ≃ₐ[E] (E ⊗[K] A) :=
  (Algebra.TensorProduct.assoc K F E E F A).symm.trans <|
    Algebra.TensorProduct.congr (Algebra.TensorProduct.rid F E E)
      (AlgEquiv.refl : A ≃ₐ[K] A)

end Restriction

abbrev LocalValue := AddCircle (1 : ℚ)

/-- The class of one half in ℚ/ℤ. -/
def half : LocalValue := ((1 / 2 : ℚ) : AddCircle (1 : ℚ))

theorem half_twice : (2 : ℕ) • half = 0 := by
  rw [half, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  convert AddCircle.coe_period (1 : ℚ) using 2
  norm_num

theorem half_mod (f : ℕ) : f • half = (f % 2) • half := by
  calc
    f • half = (f % 2 + 2 * (f / 2)) • half := by rw [Nat.mod_add_div]
    _ = (f % 2) • half := by rw [add_smul, mul_comm, mul_smul, half_twice, smul_zero, add_zero]

theorem half_order {f h : ℕ} (hm : f % (2 * h) = h) : f • half = h • half := by
  have hmod := Nat.mod_mod_of_dvd f (dvd_mul_right 2 h)
  rw [hm] at hmod
  rw [half_mod f, half_mod h, hmod]

/-- Archimedean and nonarchimedean places of a number field. -/
abbrev Place (F : Type) [Field F] [NumberField F] := InfinitePlace F ⊕ FinitePlace F

def cls {F : Type} [Field F] (A : CSA.{0,0} F) : BrauerGroup.{0,0} F :=
  Quotient.mk (_root_.Brauer.CSA_Setoid F) A

/-- The global class field theory input consists of injectivity of
localization together with finite support and the reciprocal sum formula. -/
structure Reciprocity (F : Type) [Field F] [NumberField F] where
  inv : BrauerGroup.{0,0} F → (Place F →₀ LocalValue)
  injective : Function.Injective inv
  sum_zero : ∀ a, (inv a).sum (fun _ t => t) = 0

/-- Comparing all but one place suffices. The difference has singleton
support, so the two reciprocal sums recover its missing coordinate. -/
theorem equality_off_one {F : Type} [Field F] [NumberField F] (I : Reciprocity F)
    {A B : BrauerGroup.{0,0} F} (w : Place F)
    (he : ∀ v, v ≠ w → I.inv A v = I.inv B v) : A = B := by
  have h : I.inv A - I.inv B = Finsupp.single w (I.inv A w - I.inv B w) := by
    ext v
    rw [Finsupp.sub_apply]
    by_cases e : v = w
    · subst v
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne e, he v e, sub_self]
  have hsum : (I.inv A - I.inv B).sum (fun _ t => t) = 0 := by
    rw [Finsupp.sum_sub_index (by intros; rfl), I.sum_zero, I.sum_zero, sub_zero]
  rw [h, Finsupp.sum_single_index (by rfl)] at hsum
  apply I.injective
  apply sub_eq_zero.mp
  rw [h, hsum, Finsupp.single_zero]

end
end NumberFieldES.Brauer

open NumberField Ideal
open scoped TensorProduct
namespace NumberFieldES.Brauer
noncomputable section

section Theory
variable (L : Type) [Field L] [NumberField L]
local notation3 "T" => maximalRealSubfield L

/-- Presentation of the degree-two cyclic algebra with parameter −c.
In a quadratic extension the nonidentity automorphism is unique. -/
def CyclicPresentation (B : CSA.{0,0} T) (c : ℕ) : Prop :=
  Module.finrank T B = 4 ∧
    ∃ (σ : Gal(L/T)) (i : L →ₐ[T] B) (j : B), σ ≠ 1 ∧ j * j = -(c : B) ∧
      ∀ x, j * i x = i (σ x) * j

/-- The local inputs are uniform in the algebras and the parameter, with no
assumption on the conductor or on the order of Frobenius. At finite places
the cyclic formula is the unramified norm criterion. The valuation of an
integer in T is its rational valuation multiplied by the ramification index.
The extension formula uses local degree e·f. -/
structure LocalTheory extends Reciprocity T where
  ratReal : BrauerGroup.{0,0} ℚ → LocalValue
  ratFinite : BrauerGroup.{0,0} ℚ → ℕ → LocalValue
  restrict_real : ∀ (A : CSA.{0,0} ℚ) (A' : CSA.{0,0} T),
    (T ⊗[ℚ] A ≃ₐ[T] A') → ∀ v : InfinitePlace T, v.IsReal →
      inv (cls A') (.inl v) = ratReal (cls A)
  restrict_finite : ∀ (A : CSA.{0,0} ℚ) (A' : CSA.{0,0} T),
    (T ⊗[ℚ] A ≃ₐ[T] A') → ∀ w : FinitePlace T,
      inv (cls A') (.inr w) =
        (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) •
          ratFinite (cls A) (residuePrime w)
  cyclic_real : IsCMField L → ∀ (B : CSA.{0,0} T) (c : ℕ), 0 < c →
    CyclicPresentation L B c → ∀ v : InfinitePlace T, v.IsReal →
      inv (cls B) (.inl v) = half
  cyclic_unramified : IsCMField L → ∀ (B : CSA.{0,0} T) (c : ℕ), 0 < c →
    CyclicPresentation L B c → ∀ (w : FinitePlace T) (P : Ideal (𝓞 L)), P.IsMaximal →
    P.LiesOver w.asIdeal → P.ramificationIdx (𝓞 T) = 1 →
      inv (cls B) (.inr w) =
        if P.inertiaDeg (𝓞 T) = 2 then
          (w.asIdeal.ramificationIdx ℤ * padicValNat (residuePrime w) c) • half
        else 0

variable {L}

/-- Rational quaternion algebra ramified at p and infinity. -/
def LocalTheory.HamiltonAt (I : LocalTheory L) (p : ℕ) (H : CSA.{0,0} ℚ) : Prop :=
  Module.finrank ℚ H = 4 ∧ I.ratReal (cls H) = half ∧
    ∀ r : ℕ, r.Prime → I.ratFinite (cls H) r = if r = p then half else 0
end Theory

/-- Choices of the sign parameter in the two cases of Lemma 4. -/
def Parameter (n p f c : ℕ) : Prop :=
  (c = 1 ∧ p ∣ n) ∨ (c = p ^ f ∧ (p ∣ n ∨ n ∣ p ^ f + 1))

variable {n p f c : ℕ}

theorem Parameter.positive (hc : Parameter n p f c) (hp : p.Prime) : 0 < c := by
  rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Nat.one_pos
  · exact pow_pos hp.pos _

theorem Parameter.unit_away (hc : Parameter n p f c) (hp : p.Prime)
    {r : ℕ} (hr : r.Prime) (hrp : r ≠ p) : padicValNat r c = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hr.not_dvd_one
  · exact fun hd => hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hd))

theorem Parameter.unramified_prime (hc : Parameter n p f c) (hn : ¬ p ∣ n) :
    c = p ^ f ∧ n ∣ p ^ f + 1 := by
  rcases hc with ⟨_, hp⟩ | ⟨h, hp⟩
  · exact (hn hp).elim
  · exact ⟨h, hp.resolve_left hn⟩

section Comparison
variable (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
local notation3 "T" => maximalRealSubfield L

set_option maxHeartbeats 900000 in
/-- At every finite place away from the conductor, compare the two
invariants. The only non-unit calculation occurs over p when p ∤ n. -/
theorem finite_comparison (I : LocalTheory L) {B HT : CSA.{0,0} T} {H : CSA.{0,0} ℚ}
    (hp : p.Prime) (hn : 2 < n) (hc : Parameter n p f c)
    (hB : CyclicPresentation L B c) (hH : I.HamiltonAt p H)
    (eHT : T ⊗[ℚ] H ≃ₐ[T] HT) (w : FinitePlace T) (hw : ¬ residuePrime w ∣ n) :
    I.inv (cls B) (.inr w) = I.inv (cls HT) (.inr w) := by
  have hcm := IsCyclotomicExtension.Rat.isCMField L (S := {n}) ⟨n, rfl, hn⟩
  have : NeZero n := ⟨by omega⟩
  have hr := residuePrime_prime w
  have : Fact (residuePrime w).Prime := ⟨hr⟩
  have hwr := residuePrime_liesOver w
  obtain ⟨P, hP, hPw⟩ := exists_maximal_ideal_liesOver_of_isIntegral w.asIdeal (S := 𝓞 L)
  have hu := unramified L w.asIdeal P hw
  rw [I.cyclic_unramified hcm B c (hc.positive hp) hB w P hP hPw hu.2,
      I.restrict_finite H HT eHT w, hH.2.2 _ hr]
  by_cases ep : residuePrime w = p
  · subst p
    obtain ⟨rfl, hd⟩ := hc.unramified_prime hw
    obtain ⟨h, _, _, hm, hdeg, _, hi⟩ := real_subfield_degree L hn w.asIdeal P hw hd
    rw [ite_eq_left hi, ite_eq_left rfl, hdeg, hu.1, one_mul, padicValNat.prime_pow]
    exact half_order hm
  · rw [ite_eq_right ep, hc.unit_away hp hr ep, mul_zero, zero_smul, smul_zero, ite_self]

/-- At the real places both algebras are ramified. The conductor prime
is settled by reciprocity after the finite-place computation. -/
theorem compare_over_T (I : LocalTheory L) {B HT : CSA.{0,0} T} {H : CSA.{0,0} ℚ}
    (hp : p.Prime) (hn : 2 < n) (hs : n.Prime ∨ n = 4) (hc : Parameter n p f c)
    (hB : CyclicPresentation L B c) (hH : I.HamiltonAt p H)
    (eHT : T ⊗[ℚ] H ≃ₐ[T] HT) :
    IsBrauerEquivalent B HT := by
  have hcm := IsCyclotomicExtension.Rat.isCMField L (S := {n}) ⟨n, rfl, hn⟩
  obtain ⟨w, hw⟩ := exceptional_place L hs
  have he : cls B = cls HT := by
    apply equality_off_one I.toReciprocity (.inr w)
    rintro (v|v) hne
    · have hv := IsTotallyReal.isReal v
      rw [I.cyclic_real hcm B c (hc.positive hp) hB v hv,
          I.restrict_real H HT eHT v hv, hH.2.1]
    · exact finite_comparison L I hp hn hc hB hH eHT v
        (fun hd => hne (congrArg Sum.inr (hw v hd)))
  exact Quotient.exact he

/-- The desired equality over E, with the actual tensor products and
stable matrix isomorphism realizing restriction in the Brauer group. -/
theorem compare_over_E {E : Type} [Field E] [CharZero E] [Algebra T E]
    (I : LocalTheory L) {B HT : CSA.{0,0} T} {H : CSA.{0,0} ℚ} {C R : CSA.{0,0} E}
    (hp : p.Prime) (hn : 2 < n) (hs : n.Prime ∨ n = 4) (hc : Parameter n p f c)
    (hB : CyclicPresentation L B c) (hH : I.HamiltonAt p H)
    (eHT : T ⊗[ℚ] H ≃ₐ[T] HT) (eC : E ⊗[T] B ≃ₐ[E] C) (eR : E ⊗[ℚ] H ≃ₐ[E] R) :
    IsBrauerEquivalent C R := by
  have e : (E ⊗[T] HT) ≃ₐ[E] R :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) eHT.symm).trans <|
      (extend_twice ℚ T E H).trans eR
  exact restrict_equivalence eC e (compare_over_T L I hp hn hs hc hB hH eHT)

end Comparison
end
end NumberFieldES.Brauer

#print axioms NumberFieldES.Brauer.residue_order
#print axioms NumberFieldES.Brauer.real_subfield_degree
#print axioms NumberFieldES.Brauer.unique_conductor_place
#print axioms NumberFieldES.Brauer.compare_over_T
#print axioms NumberFieldES.Brauer.compare_over_E
