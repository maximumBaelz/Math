import InterfaceCusp
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace Interface

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups Laplacian ContDiff Topology

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : Fill.Form} {μ : ℝ}

open Quarter (maassHecke)
open GeneralLinearForms.MainStatements₂.Classical2 (hecke Kind)

/-- Both terms of the prime-index divisor sum, written in the normalization
used in Maass.lean and Hecke.lean. The function need not be automorphic. -/
def normalized {N : ℕ} (χ : DirichletCharacter ℂ N) (p : ℕ)
    (f : Fill.Form) (z : ℍ) : ℂ :=
  (Real.sqrt p : ℂ)⁻¹ *
    (χ p * f ((p : ℂ) * z) + ∑ b ∈ Finset.range p, f (((z : ℂ) + b) / p))

variable {p : ℕ}

theorem prime_pairs (hp : p.Prime) :
    p.divisorsAntidiagonal = {(p, 1), (1, p)} := by
  ext ⟨a,b⟩
  rw [Nat.mem_divisorsAntidiagonal]
  change a * b = p ∧ p ≠ 0 ↔ _
  constructor
  · rintro ⟨h, _⟩
    rcases (Nat.dvd_prime hp).mp (show a ∣ p from ⟨b, h.symm⟩) with rfl | rfl
    · simp only [one_mul] at h
      simp [h]
    · have hb := Nat.mul_left_cancel hp.pos (h.trans (mul_one a).symm)
      simp [hb]
  · intro h
    rcases Finset.mem_insert.mp h with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨mul_one _, hp.ne_zero⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
      exact ⟨one_mul _, hp.ne_zero⟩

theorem restrict_mul (hp : p.Prime) (f : Fill.Form) (z : ℍ) :
    restrict f (ofComplex ((p : ℂ) * z)) = f ((p : ℂ) * z) := by
  apply restrict_apply
  simp
  exact mul_pos (show (0 : ℝ) < p by exact_mod_cast hp.pos) z.im_pos

theorem restrict_div (hp : p.Prime) (f : Fill.Form) (z : ℍ) (b : ℕ) :
    restrict f (ofComplex (((z : ℂ) + b) / p)) = f (((z : ℂ) + b) / p) := by
  apply restrict_apply
  rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
  exact div_pos z.im_pos (by exact_mod_cast hp.pos)

/-- Challenge 24892, including both kinds of primes. -/
theorem maassHecke_prime (hp : p.Prime) (χ : DirichletCharacter ℂ N)
    (f : Fill.Form) (z : ℍ) :
    maassHecke χ p (restrict f) z = normalized χ p f z := by
  have ne : (p, 1) ≠ (1, p) := fun e => hp.ne_one (congrArg Prod.fst e)
  rw [maassHecke, prime_pairs hp, Finset.sum_pair ne]
  simp only [Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, add_zero, div_one,
    map_one, one_mul, restrict_mul hp, restrict_div hp, normalized]

/-- Challenge 18069 uses division on the right. -/
theorem divided_prime (hp : p.Prime) (χ : DirichletCharacter ℂ N)
    (f : Fill.Form) (z : ℍ) :
    (χ p * restrict f (ofComplex (p * z)) +
        ∑ b ∈ Finset.range p, restrict f (ofComplex ((z + b) / p))) / Real.sqrt p =
      normalized χ p f z := by
  simp only [restrict_mul hp, restrict_div hp, normalized]
  rw [div_eq_mul_inv, mul_comm]

/-- A separate check on the alternate weight-zero Hecke operator at
Challenge 20492. No character assumption or coprimality is used here. -/
theorem classical_prime (hp : p.Prime) (χ : DirichletCharacter ℂ N)
    (t : ℝ) (f : Fill.Form) (z : ℍ) :
    hecke (.maass t) χ (restrict f) p z = normalized χ p f z := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt p : ℂ)^2 = p := by
    exact_mod_cast Real.sq_sqrt hpos.le
  simp only [hecke, Kind.k, zero_sub, zpow_neg, zpow_one, restrict_mul hp, restrict_div hp,
    normalized]
  field_simp
  rw [hsq, mul_comm]

theorem good_prime (l : Fill.Good N) (χ : DirichletCharacter ℂ N)
    (f : Fill.Form) (z : ℍ) :
    maassHecke χ l.val (restrict f) z = Fill.op χ l f z :=
  maassHecke_prime l.property.1 χ f z

theorem char_bad (hp : p.Prime) (hd : p ∣ N) (χ : DirichletCharacter ℂ N) :
    χ p = 0 :=
  MulChar.map_nonunit χ (by
    rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
    exact not_not.mpr hd)

theorem bad_prime (hp : p.Prime) (hd : p ∣ N) (χ : DirichletCharacter ℂ N)
    (f : Fill.Form) (z : ℍ) :
    maassHecke χ p (restrict f) z =
      (Real.sqrt p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (((z : ℂ) + b) / p) := by
  rw [maassHecke_prime hp, normalized, char_bad hp hd χ, zero_mul, zero_add]

theorem trivial_prime (hp : p.Prime) (f : Fill.Form) (z : ℍ) :
    normalized (1 : DirichletCharacter ℂ N) p f z =
      (Real.sqrt p : ℂ)⁻¹ *
        ((if p ∣ N then 0 else f ((p : ℂ) * z)) +
          ∑ b ∈ Finset.range p, f (((z : ℂ) + b) / p)) := by
  unfold normalized
  by_cases h : p ∣ N
  · rw [ite_eq_left h, char_bad hp h, zero_mul]
  · have unit : IsUnit (p : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_iff_not_dvd.mpr h)
    rw [ite_eq_right h, MulChar.one_apply unit, one_mul]

theorem prime_equation (hp : p.Prime) {c : ℂ} :
    Selberg.HeckeEq N p f c ↔
      maassHecke (1 : DirichletCharacter ℂ N) p (restrict f) = c • restrict f := by
  rw [funext_iff]
  simp only [maassHecke_prime hp, trivial_prime hp, Pi.smul_apply, smul_eq_mul]
  rfl

end Interface
