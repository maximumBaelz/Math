import RankinValue
import Mathlib.NumberTheory.Divisors

/-!
# Evaluation from a finite representation count

The analytic identity at the hexagonal point can alternatively be deduced
from the finite count of solutions of `c² + cd + d² = n`. Here we verify
the regroupings in this deduction, including the signed character series.
-/

set_option autoImplicit false
noncomputable section
open Real Set UpperHalfPlane
namespace Fill.Surface
namespace Rankin
open Rows

def chi (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

def chiTerm (n : ℕ) : ℝ := chi n / (n : ℝ)^2
def squareTerm (n : ℕ) : ℝ := 1 / (n : ℝ)^2
def index : ℕ ⊕ ℕ → ℕ := Sum.elim (fun n => 3*n + 1) (fun n => 3*n + 2)

lemma index_inj : Function.Injective index := by
  rintro (n|n) (m|m) <;> simp [index] <;> omega

lemma chiSum : HasSum chiTerm L₃ := by
  have hz : ∀ n ∉ range index, chiTerm n = 0 := by
    intro n hn
    have h1 : n % 3 ≠ 1 := fun h => hn ⟨.inl (n/3), by simp [index]; omega⟩
    have h2 : n % 3 ≠ 2 := fun h => hn ⟨.inr (n/3), by simp [index]; omega⟩
    simp [chiTerm, chi, h1, h2]
  apply (index_inj.hasSum_iff hz).mp
  let f (n : ℕ) : ℝ := 1 / (3*n + 1 : ℝ)^2
  let g (n : ℕ) : ℝ := 1 / (3*n + 2 : ℝ)^2
  have hs (c : ℕ) : Summable (fun n : ℕ => 1 / (3*n + c : ℝ)^2) := by
    have hi : Function.Injective (fun n : ℕ => 3*n + c) := by
      intro n m h
      dsimp only at h
      omega
    simpa [Function.comp_def] using hasSum_zeta_two.summable.comp_injective hi
  have hf : Summable f := by simpa [f] using hs 1
  have hg : Summable g := by simpa [g] using hs 2
  have he : L₃ = (∑' n, f n) + -(∑' n, g n) := by
    rw [← sub_eq_add_neg]
    exact hf.tsum_sub hg
  rw [he]
  apply HasSum.sum
  · convert hf.hasSum using 1
    funext n
    have h : (3*n+1) % 3 = 1 := by omega
    simp [index, chiTerm, chi, h, f]
  · convert hg.hasSum.neg using 1
    funext n
    have h : (3*n+2) % 3 = 2 := by omega
    simp [index, chiTerm, chi, h, g, neg_div]

def divSum (n : ℕ) : ℝ := ∑ d ∈ n.divisors, chi d

def prodIndex (p : ℕ × ℕ) := p.1 * p.2
def prodTerm (p : ℕ × ℕ) := chiTerm p.1 * squareTerm p.2

lemma prod_fiber (n : ℕ) :
    (∑' p : prodIndex ⁻¹' {n}, prodTerm p.val) = divSum n / (n : ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    have hz (p : prodIndex ⁻¹' {0}) : prodTerm p.val = 0 := by
      have hp : p.val.1 * p.val.2 = 0 := p.property
      rcases mul_eq_zero.mp hp with h|h <;> simp [prodTerm,chiTerm,squareTerm,h]
    simp [hz]
  have he : prodIndex ⁻¹' {n} = (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
    ext p
    simp [prodIndex, hn]
  rw [he, Finset.tsum_subtype', divSum, Finset.sum_div]
  refine Eq.trans ?_ (Nat.sum_divisorsAntidiagonal (fun i _ => chi i / (n : ℝ)^2))
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [prodTerm, chiTerm, squareTerm, div_mul_div_comm, mul_one, ← mul_pow,
    ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]

theorem divSum_series :
    HasSum (fun n : ℕ => divSum n / (n : ℝ)^2) (L₃ * zeta 2) := by
  have hs : HasSum squareTerm (zeta 2) := by rw [zeta_two]; exact hasSum_zeta_two
  have hm : HasSum prodTerm (L₃ * zeta 2) :=
    chiSum.mul hs (summable_mul_of_summable_norm chiSum.summable.norm hs.summable.norm)
  exact (hm.tsum_fiberwise prodIndex).congr_fun (fun n => (prod_fiber n).symm)

def normIndex (v : Row) : ℕ := (v.1^2 + v.1 * v.2 + v.2^2).toNat

lemma normIndex_cast (v : Row) :
    (normIndex v : ℤ) = v.1^2 + v.1 * v.2 + v.2^2 := by
  apply Int.toNat_of_nonneg
  nlinarith [sq_nonneg v.1, sq_nonneg v.2, sq_nonneg (v.1 + v.2)]

lemma hexForm_cast (v : Row) : hexForm v = normIndex v := by
  rw [← Int.cast_natCast, normIndex_cast, hexForm]
  push_cast
  rfl

lemma reps_finite (n : ℕ) : (normIndex ⁻¹' {n}).Finite := by
  let b := (n : ℤ) + 1
  have h := finite_Icc (-b) b
  apply (h.prod h).subset
  intro v hv
  have he : normIndex v = n := hv
  have hn := normIndex_cast v
  rw [he] at hn
  have hu : v.1^2 + v.2^2 ≤ 2 * (n : ℤ) := by nlinarith [sq_nonneg (v.1 + v.2)]
  change (-b ≤ v.1 ∧ v.1 ≤ b) ∧ (-b ≤ v.2 ∧ v.2 ≤ b)
  unfold b
  have h1 : v.1^2 ≤ ((n : ℤ)+1)^2 := by nlinarith [sq_nonneg v.2,sq_nonneg (n : ℤ)]
  have h2 : v.2^2 ≤ ((n : ℤ)+1)^2 := by nlinarith [sq_nonneg v.1,sq_nonneg (n : ℤ)]
  constructor <;> apply abs_le.mp <;> apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp <;>
    rw [sq_abs] <;> assumption

def reps (n : ℕ) := Nat.card (normIndex ⁻¹' {n})

/-- The classical finite representation formula, with both signs counted. -/
def RepresentationCount : Prop := ∀ n : ℕ, n ≠ 0 → (reps n : ℝ) = 6 * divSum n

lemma norm_fiber (n : ℕ) :
    (∑' v : normIndex ⁻¹' {n}, hexTerm v.val) = (reps n : ℝ) / (n : ℝ)^2 := by
  let _ := (reps_finite n).fintype
  have h (v : normIndex ⁻¹' {n}) : hexTerm v.val = 1 / (n : ℝ)^2 := by
    rw [hexTerm,hexForm_cast,show normIndex v.val = n from v.property]
  simp only [h,tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, reps,
    Nat.card_eq_fintype_card, mul_one_div]

theorem hexagonal_of_count (hr : RepresentationCount) : HexagonalValue := by
  have hq := hex_summable.hasSum.tsum_fiberwise normIndex
  have hh : HasSum (fun n : ℕ => 6 * (divSum n / (n : ℝ)^2)) (∑' v, hexTerm v) := by
    apply hq.congr_fun
    intro n
    rw [norm_fiber]
    by_cases hn : n = 0
    · simp [hn]
    · rw [hr n hn, mul_div_assoc]
  unfold HexagonalValue
  rw [hh.unique (divSum_series.mul_left 6)]
  ring

end Rankin

theorem rankinValue_of_count (hmin : Rankin.Minimal) (hr : Rankin.RepresentationCount) :
    RankinValue :=
  rankinValue_of_epstein hmin (Rankin.hexagonal_of_count hr)

end Fill.Surface
