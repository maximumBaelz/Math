import Evaluation

/-!
# From points and logarithms to the spectral theorem

This file makes explicit the input used from the analytic subgroup theorem
on a simple abelian variety. No assertion about the dimension of a logarithm
matrix is assumed. The curve computation supplies the regular differentials.
-/

noncomputable section
namespace OrbitRanks
open Matrix
variable {F K G : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup G]
variable {d k n r : ℕ}

/-- Hyperplane consequence of the analytic subgroup theorem in the simple case. -/
def SimpleLog (F : Type*) [Field F] [Algebra F K] (L : G →+ (Fin d → K)) : Prop :=
  ∀ x (c : Fin d → F), c ≠ 0 → ∑ i, c i • L x i = 0 → IsOfFinAddOrder x

lemma SimpleLog.independence {L : G →+ (Fin d → K)}
    (hs : SimpleLog F L) {P : G} (hp : ¬ IsOfFinAddOrder P) :
    LinearIndependent F (L P) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  have h : c = 0 := by
    by_contra hne
    exact hp (hs P c hne hc)
  rw [h]
  exact fun _ => rfl

/-- Invariant differentials given by B, with L written in eigen-coordinates. -/
def logs (B : Matrix (Fin d) (Fin d) F) (L : G →+ (Fin d → K)) (X : Fin k → G) :=
  B.map (algebraMap F K) * Matrix.of (fun a j => L (X j) a)

variable [CharZero K]

theorem independence_of_logs {B : Matrix (Fin d) (Fin d) F}
    {L : G →+ (Fin d → K)} {X : Fin k → G}
    (hi : LinearIndependent ℚ (logs B L X).col) : LinearIndependent ℤ X := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h : ∑ a, (c a : ℚ) • (logs B L X).col a = 0 := by
    ext i
    have h0 (b : Fin d) : ∑ a, (c a : K) * L (X a) b = 0 := by
      have hv := congrFun (congrArg L hc) b
      simpa [map_sum, map_zsmul, Finset.sum_apply, zsmul_eq_mul] using hv
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, logs,
      Matrix.mul_apply, of_apply, Pi.zero_apply, Rat.smul_def, Rat.cast_intCast, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp_rw [mul_left_comm (c _ : K)]
    rw [← Finset.mul_sum, h0, mul_zero]
  exact_mod_cast Fintype.linearIndependent_iff.mp hi _ h j

omit [CharZero K] in
lemma iterated_eigenvalue (L : G →+ (Fin d → K)) (δ : G →+ G) (P : G)
    (z : Fin d → F) (act : ∀ x i, L (δ x) i = algebraMap F K (z i) * L x i)
    (m : ℕ) (i : Fin d) :
    L (δ^[m] P) i = (algebraMap F K (z i))^m * L P i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', act, ih, pow_succ', mul_assoc]

/-- Rows for x^(a-1) dx / y^b, listing the a=1 rows in increasing
order of the exponent n-b, followed by the a=2 rows in the same order. -/
def active (n : ℕ) := n - 1 - n/3

def index (hn : 5 ≤ n) (i : Fin (n-1)) : Fin (active n) :=
  if h : i.val < active n then ⟨i.val, h⟩
  else ⟨i.val - active n, by unfold active at *; omega⟩

theorem index_onto (hn : 5 ≤ n) : Function.Surjective (index hn) := by
  intro i
  have h := i.isLt
  refine ⟨⟨i.val, by unfold active at h; omega⟩, ?_⟩
  simp [index, h]

theorem second_block (hp : n.Prime) (hn : 5 ≤ n) {b : ℕ} (hb : b < n) :
    (2 * n < 3 * b ↔ 1 ≤ n - b ∧ n - b ≤ n / 3) := by
  have hx : ¬ 3 ∣ n := fun h =>
    ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  omega

variable [CharZero F] [Normal ℚ F]

/-- The complete cyclic implication at the level of the group of points.
The geometric inputs are the action on the listed differentials and SimpleLog. -/
theorem catalan_orbit (hp : n.Prime) (hn : 5 ≤ n) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (L : G →+ (Fin (n-1) → K)) (hs : SimpleLog F L) (δ : G →+ G)
    (act : ∀ x i, L (δ x) i =
      algebraMap F K (ζ ^ ((index hn i).val + 1)) * L x i)
    (B : Matrix (Fin (n-1)) (Fin (n-1)) F) (hb : B.det ≠ 0)
    (P : G) (hnt : ¬ IsOfFinAddOrder P) (J : Fin k ↪ Fin n) (hk : k < n) :
    let X := fun j => δ^[(J j).val] P
    let M := logs B L X
    LinearIndependent ℤ X ∧ M.rank = min (active n) k ∧ structuralRank F M = k ∧
      (M.rank = structuralRank F M ↔ k ≤ active n) ∧
      structuralRank F M - M.rank = k - active n := by
  let X := fun j => δ^[(J j).val] P
  have eq : logs B L X = orbit B (L P) (index hn) (nodes ζ J) := by
    unfold logs orbit
    congr 1
    ext i j
    rw [of_apply, diagonal_mul, submatrix_apply]
    unfold X
    rw [iterated_eigenvalue L δ P _ act, mul_comm]
    simp only [powers, of_apply, Function.comp_apply, nodes, id_eq, map_pow]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have H := all_bases hp hn hζ J hk rfl rfl hb (hs.independence hnt) (index_onto hn)
  have hX : LinearIndependent ℤ X := by
    apply independence_of_logs (B := B) (L := L)
    rw [eq]
    exact H.1
  refine ⟨hX, ?_⟩
  rw [show logs B L (fun j => δ^[(J j).val] P) = _ from eq]
  exact H.2

def combinations (δ : G →+ G) (P : G) (A : Matrix (Fin r) (Fin k) ℤ) : Fin k → G :=
  fun j => ∑ a, A a j • (δ^[a.val] P)

/-- Polynomial images of a single non-torsion point, in any differential basis. -/
theorem polynomial_points (L : G →+ (Fin d → K)) (hs : SimpleLog F L)
    (z : Fin r → F) (e : Fin d → Fin r) (δ : G →+ G)
    (act : ∀ x i, L (δ x) i = algebraMap F K (z (e i)) * L x i)
    (hr : 0 < r) (hd : r ≤ d) (hz : Function.Injective z)
    (full : ∀ i x, IsConjRoot ℚ x (z i) ↔ ∃ j, z j = x)
    (B : Matrix (Fin d) (Fin d) F) (hb : B.det ≠ 0)
    (P : G) (hnt : ¬ IsOfFinAddOrder P) (A : Matrix (Fin r) (Fin k) ℤ)
    (ha : (A.map (Int.castRingHom ℚ)).rank = k) :
    let X := combinations δ P A
    let M := logs B L X
    let D := (evalTable z (A.map (Int.castRingHom ℚ))).submatrix e id
    LinearIndependent ℤ X ∧ M.rank = D.rank ∧ structuralRank F M = k ∧
      (M.rank = structuralRank F M ↔ LinearIndependent F D.col) ∧
      IsGreatest (Set.range fun f : K →ₗ[F] K => (M.map f).rank) D.rank := by
  let A' := A.map (Int.castRingHom ℚ)
  let D := (evalTable z A').submatrix e id
  have eq : logs B L (combinations δ P A) = spectral B (L P) D := by
    unfold logs spectral
    congr 1
    ext i j
    rw [of_apply, diagonal_mul, Matrix.map_apply]
    simp only [combinations, map_sum, Finset.sum_apply, map_zsmul, Pi.smul_apply]
    simp only [zsmul_eq_mul, iterated_eigenvalue L δ P (z ∘ e) act, D, submatrix_apply, id_eq,
      evalTable, Matrix.mul_apply, vandermonde_apply, Matrix.map_apply, A',
      Int.coe_castRingHom, map_sum, map_mul, map_pow, map_intCast, Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  have ht := polynomial_images z A' e hr hd hz full ha hb (hs.independence hnt)
  have hi : LinearIndependent ℤ (combinations δ P A) := by
    apply independence_of_logs (B := B) (L := L)
    rw [eq]
    exact ht.1
  dsimp only
  rw [eq]
  exact ⟨hi, ht.2⟩

end OrbitRanks
end
