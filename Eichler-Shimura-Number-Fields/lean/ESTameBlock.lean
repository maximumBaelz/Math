import ESArtinWeight
import ESCyclicBridge

/-!
# Exact tame conductor on the special-fibre block

The dual two-dimensional representation on inertia has no fixed vector
at a bad place. Its exponent divides the order of the inertia image.
When p−1 does not divide 2g this order is prime to p, so the Artin
sum is exactly two.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace NumberFieldES.GoodReduction.GeometricPlace

open NumberField Matrix Module
open CharactersWithLocalConditions (Fld Zb)
open WeilDeligneTheory (Pt WeilDeligneRep₂)
open NumberFieldES.Conductor
open MainClauses.ArithmeticGeometry (IsArtinExponent)

variable {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [NumberField E]
    {A : InertiaData.{0,0} K} {v : Place K} (B : GeometricPlace E A v)
    {x : Pt}

/-- The parameter restricted to inertia agrees with the dual geometric
block, allowing coefficient and basis changes. -/
def ParameterBlock (x : Pt) (V : WeilDeligneRep₂ x.k x.P ℂ 2) : Prop :=
  ∃ (ι : B.Ω →+* ℂ) (q : Conductor.J x →* A.image v) (C : Matrix (Fin 2) (Fin 2) ℂ),
    Function.Surjective q ∧ IsUnit C ∧ ∀ g : x.W, ∀ hg : g.val ∈ Conductor.J x,
      C * V.ρ g = ((B.fibre.r (B.fibre.X (q ⟨g.val, hg⟩)⁻¹)).map ι)ᵀ * C

theorem no_invariants (hv : v ∈ A.bad) (V : WeilDeligneRep₂ x.k x.P ℂ 2)
    (hm : B.ParameterBlock x V) : V.inv = ⊥ := by
  obtain ⟨ι, q, C, hq, hC, hV⟩ := hm
  obtain ⟨u, hu⟩ := (A.mem_bad v).mp hv
  obtain ⟨g, hg⟩ := hq (A.action v u)
  have hn : q g ≠ 1 := hg ▸ hu
  let w : x.W := Subgroup.inclusion (in_weil_group x) g
  apply eq_bot_iff.mpr
  intro z hz
  unfold WeilDeligneRep₂.inv at hz
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz
  have he : C * V.ρ w = ((B.fibre.r (B.fibre.X (q g)⁻¹)).map ι)ᵀ * C :=
    hV w g.property
  rw [Submodule.mem_bot]
  apply Matrix.mulVec_injective_of_isUnit hC
  rw [Matrix.mulVec_zero]
  apply B.dual_no_fixed ι hn
  rw [Matrix.mulVec_mulVec, ← he, ← Matrix.mulVec_mulVec, hz w g.property]

theorem inertia_exponent (V : WeilDeligneRep₂ x.k x.P ℂ 2) (hm : B.ParameterBlock x V)
    (g : x.W) (hg : g.val ∈ Conductor.J x) : V.ρ g ^ A.order v = 1 := by
  obtain ⟨ι, q, C, _, hC, hV⟩ := hm
  let u := (q ⟨g.val, hg⟩)⁻¹
  let T := ((B.fibre.r (B.fibre.X u)).map ι)ᵀ
  have hT : T ^ A.order v = 1 := by
    unfold T InertiaData.order
    rw [← Matrix.transpose_pow, ← RingHom.mapMatrix_apply, ← map_pow, ← map_pow,
      ← map_pow, pow_card_eq_one', map_one, map_one, map_one, Matrix.transpose_one]
  have he (n : ℕ) : C * V.ρ g ^ n = T ^ n * C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, hV g hg, ← mul_assoc]
  apply hC.mul_left_cancel
  rw [he, hT, one_mul, mul_one]

theorem tame_bad_two (hv : v ∈ A.bad) (localTheory : B.BrauerInput)
    (hp : ¬ B.p - 1 ∣ 2 * finrank ℚ E) (hP : (B.p : Zb) ∈ x.P)
    {a : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ 2) (hm : B.ParameterBlock x V)
    (ha : IsArtinExponent (x := x) V a) : a = 2 :=
  tame_two_of_inclusion V ha (B.no_invariants hv V hm) (in_weil_group x) B.prime
    (B.tame_order localTheory hp).1 (B.inertia_exponent V hm) (wild_weight B.prime hP)

section Form

variable {k : Fld} [NumberField k] {A' : InertiaData.{0,0} k} {w : Place k}
    (D : GeometricPlace E A' w)

/-- The residue prime of the fibre belongs to the chosen ideal of gln. -/
theorem prime_at_place (x : Pt) (ov : x.P.under (𝓞 k) = w.asIdeal) : (D.p : Zb) ∈ x.P := by
  have hh := w.asIdeal.absNorm_mem
  rw [D.norm, Nat.cast_pow] at hh
  have hm : (D.p : 𝓞 k) ∈ w.asIdeal := w.isPrime.mem_of_pow_mem D.f hh
  rw [← ov] at hm
  change algebraMap (𝓞 k) Zb (D.p : 𝓞 k) ∈ x.P at hm
  rwa [map_natCast] at hm

/-- The exponent at a bad place, for any choice of prime above it. -/
theorem tame_at_place (hv : w ∈ A'.bad) (localTheory : D.BrauerInput)
    (hp : ¬ D.p - 1 ∣ 2 * finrank ℚ E) (ov : x.P.under (𝓞 k) = w.asIdeal)
    {a : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ 2) (hm : D.ParameterBlock x V)
    (ha : IsArtinExponent (x := x) V a) : a = 2 :=
  D.tame_bad_two hv localTheory hp (D.prime_at_place x ov) V hm ha

theorem large_prime_at_place (hv : w ∈ A'.bad) (localTheory : D.BrauerInput)
    (hp : 2 * finrank ℚ E + 1 < D.p) (ov : x.P.under (𝓞 k) = w.asIdeal)
    {a : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ 2) (hm : D.ParameterBlock x V)
    (ha : IsArtinExponent (x := x) V a) : a = 2 := by
  refine D.tame_at_place hv localTheory ?_ ov V hm ha
  intro hd
  have he := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) (Module.finrank_pos (R := ℚ) (M := E))) hd
  omega

end Form

end NumberFieldES.GoodReduction.GeometricPlace

#print axioms NumberFieldES.GoodReduction.GeometricPlace.no_invariants
#print axioms NumberFieldES.GoodReduction.GeometricPlace.inertia_exponent
#print axioms NumberFieldES.GoodReduction.GeometricPlace.tame_bad_two
#print axioms NumberFieldES.GoodReduction.GeometricPlace.prime_at_place
#print axioms NumberFieldES.GoodReduction.GeometricPlace.tame_at_place
#print axioms NumberFieldES.GoodReduction.GeometricPlace.large_prime_at_place