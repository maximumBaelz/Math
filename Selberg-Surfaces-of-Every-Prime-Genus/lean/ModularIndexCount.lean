import ModularIndexLift
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
open Matrix CongruenceSubgroup
open scoped MatrixGroups
namespace Fill.Surface.SLCount

def primitiveEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Primitive R ≃ Primitive S := by
  refine Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) ?_
  rintro ⟨a, b⟩
  change IsCoprime a b ↔ IsCoprime (e a) (e b)
  exact ⟨fun h => h.map e.toRingHom, fun h => by simpa using h.map e.symm.toRingHom⟩

def primitiveProd (R S : Type) [CommRing R] [CommRing S] :
    Primitive (R × S) ≃ Primitive R × Primitive S := by
  refine (Equiv.subtypeEquiv (Equiv.prodProdProdComm R S R S) ?_).trans
    Equiv.subtypeProdEquivProd
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
  change IsCoprime (a,b) (c,d) ↔ IsCoprime a c ∧ IsCoprime b d
  constructor
  · exact fun h => ⟨h.map (RingHom.fst R S), h.map (RingHom.snd R S)⟩
  · rintro ⟨⟨u, v, h⟩, ⟨u', v', h'⟩⟩
    exact ⟨(u,u'), (v,v'), Prod.ext h h'⟩

/-- The Jordan totient of order two, defined by counting primitive pairs. -/
def jordan (N : ℕ) := Nat.card (Primitive (ZMod N))

theorem jordan_mul {m n : ℕ} (h : Nat.Coprime m n) :
    jordan (m*n) = jordan m * jordan n := by
  unfold jordan
  rw [Nat.card_congr (primitiveEquiv (ZMod.chineseRemainder h)),
    Nat.card_congr (primitiveProd _ _), Nat.card_prod]

theorem jordan_one : jordan 1 = 1 := by
  have : Nonempty (Primitive (ZMod 1)) := ⟨first 1⟩
  exact Nat.card_unique

variable {p k : ℕ}

/-- Over a prime power, failure to generate means that both coordinates
are nonunits. This follows by reducing the Bézout identity modulo p. -/
lemma primitive_prime_pow (hp : p.Prime) (hk : 0 < k) (a b : ZMod (p^k)) :
    IsCoprime a b ↔ IsUnit a ∨ IsUnit b := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let e := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hz (x : ZMod (p^k)) (hn : ¬ IsUnit x) : e x = 0 := by
    rw [show e x = (x.val : ZMod p) from ZMod.cast_eq_val _, ZMod.natCast_eq_zero_iff]
    by_contra hd
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hd
    rw [ZMod.natCast_zmod_val] at hu
    exact hn hu
  constructor
  · intro h
    by_contra! he
    have h' := h.map e
    rw [hz _ he.1, hz _ he.2, isCoprime_zero_left] at h'
    exact not_isUnit_zero h'
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨↑u⁻¹, 0, by simp⟩
    · exact ⟨0, ↑u⁻¹, by simp⟩

private lemma card_split {α : Type} [Finite α] (P : α → Prop) :
    Nat.card { x // P x } + Nat.card { x // ¬ P x } = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P)

private def unitEquiv (R : Type) [CommRing R] : Rˣ ≃ { x : R // IsUnit x } where
  toFun u := ⟨u, u.isUnit⟩
  invFun x := x.property.unit
  left_inv u := Units.ext (by rfl)
  right_inv x := Subtype.ext x.property.unit_spec

lemma nonunits_prime_pow (hp : p.Prime) (hk : 0 < k) :
    Nat.card { x : ZMod (p^k) // ¬ IsUnit x } = p^(k-1) := by
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := card_split (fun x : ZMod (p^k) => IsUnit x)
  rw [← Nat.card_congr (unitEquiv _), Nat.card_eq_fintype_card (α := (ZMod (p^k))ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk, Nat.card_zmod] at h
  apply Nat.add_left_cancel (n := p^(k-1) * (p-1))
  rw [h]
  calc
    p^k = p^(k-1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
    _ = p^(k-1) * (p-1) + p^(k-1) := by rw [← mul_add_one, Nat.sub_add_cancel hp.one_le]

lemma jordan_prime_pow_add (hp : p.Prime) (hk : 0 < k) :
    jordan (p^k) + (p^(k-1))^2 = (p^k)^2 := by
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod (p^k)
  have e : { r : R × R // ¬ IsCoprime r.1 r.2 } ≃
      { x : R // ¬ IsUnit x } × { x : R // ¬ IsUnit x } := by
    refine (Equiv.subtypeEquivRight ?_).trans Equiv.subtypeProdEquivProd
    exact fun r => (not_congr (primitive_prime_pow hp hk r.1 r.2)).trans not_or
  have h := card_split (fun r : R × R => IsCoprime r.1 r.2)
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, nonunits_prime_pow hp hk,
    Nat.card_zmod] at h
  rw [sq, sq]
  exact h

theorem jordan_prime_pow (hp : p.Prime) (hk : 0 < k) :
    jordan (p^k) = (p^k)^2 - (p^(k-1))^2 :=
  Nat.eq_sub_of_add_eq (jordan_prime_pow_add hp hk)

theorem jordan_prime (hp : p.Prime) : jordan p = p^2 - 1 := by
  simpa using jordan_prime_pow hp (k := 1) (by decide)

lemma jordan_prime_pow_real (hp : p.Prime) (hk : 0 < k) :
    (jordan (p^k) : ℝ) = ((p:ℝ)^k)^2 * (1 - 1/(p:ℝ)^2) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (jordan_prime_pow_add hp hk)
  push_cast at h
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (p:ℝ)^(k-1) = (p:ℝ)^k / (p:ℝ) := by
    rw [eq_div_iff hp0, ← pow_succ, Nat.sub_add_cancel hk]
  rw [he] at h
  rw [eq_sub_iff_add_eq.mpr h, div_pow]
  ring

theorem jordan_product : ∀ N : ℕ, 0 < N →
    (jordan N : ℝ) = (N:ℝ)^2 * ∏ p ∈ N.primeFactors, (1 - 1/(p:ℝ)^2) := by
  apply Nat.recOnPosPrimePosCoprime
  · intro p k hp hk _
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, Nat.cast_pow]
    exact jordan_prime_pow_real hp hk
  · simp
  · simp [jordan_one]
  · intro m n hm hn h ih₁ ih₂ _
    rw [jordan_mul h, Nat.cast_mul, ih₁ (by omega), ih₂ (by omega), Nat.cast_mul,
      h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
    ring

end Fill.Surface.SLCount
