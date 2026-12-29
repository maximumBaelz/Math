import Comparison
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

/-! Bounds for the full Eisenstein field from its summands. The gradient
coordinates below are halves of the derivatives of the squared height. -/
structure Expansion (t y : ℝ) (j : Data) where
  I : Type
  id : I
  m : I → ℝ
  x : I → ℝ
  v : I → ℝ
  nn : ∀ n, 0 ≤ m n
  term : ∀ n, (x n)^2 + (v n)^2 = (m n)^2
  main : m id = y^2
  vertical : v id = y^2
  value : HasSum m (t^2)
  horizontal : HasSum x (t*j.x)
  vert : HasSum v (t*j.y)
  laplace : HasSum (fun n => 2*m n) (2*(j.grad + j.lap*t))

variable {t y : ℝ} {j : Data}

theorem Expansion.eigen (E : Expansion t y j) : j.grad + j.lap*t = t^2 := by
  linarith [E.laplace.unique (E.value.mul_left 2)]

theorem Expansion.grad_le (E : Expansion t y j) (ht : 0 < t) : j.grad ≤ t^2 := by
  have h0 : 0 ≤ j.grad := by unfold Data.grad; positivity
  let r := Real.sqrt j.grad
  have hr : r^2 = j.x^2+j.y^2 := Real.sq_sqrt h0
  have hpt : ∀ n, j.x * E.x n + j.y * E.v n ≤ r * E.m n := by
    intro n
    have h1 : 0 ≤ r * E.m n := mul_nonneg (Real.sqrt_nonneg _) (E.nn n)
    apply le_of_sq_le_sq _ h1
    rw [mul_pow, hr, ← E.term]
    linarith [sq_nonneg (j.x * E.v n - j.y * E.x n)]
  have hg := hasSum_le hpt ((E.horizontal.mul_left j.x).add (E.vert.mul_left j.y))
    (E.value.mul_left r)
  have he : t*r^2 ≤ r*t^2 := by rw [hr]; linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrt : r ≤ t := by
    by_contra! h
    have hh := mul_pos (mul_pos ht (ht.trans h)) (sub_pos.mpr h)
    linarith
  exact (Real.sq_sqrt h0) ▸ (show (Real.sqrt j.grad)^2 ≤ t^2 from
    (sq_le_sq₀ hr0 ht.le).mpr hrt)

theorem Expansion.reverse (E : Expansion t y j) :
    2*y^2 ≤ t^2 + t*j.y := by
  classical
  apply hasSum_le _ (hasSum_ite_eq E.id (2*y^2)) (E.value.add E.vert)
  intro n
  by_cases he : n = E.id
  · simp [he, E.main, E.vertical, two_mul]
  · rw [ite_eq_right he]
    have hq : -E.v n ≤ E.m n := by
      apply le_of_sq_le_sq _ (E.nn n)
      rw [neg_sq, ← E.term]
      nlinarith
    linarith

theorem Expansion.deficit (E : Expansion t y j) (ht : 0 < t) (hy : 0 < y) :
    y ≤ t ∧ t^2 - j.grad ≤ 4*(t^2-y^2) := by
  have h1 := E.reverse
  have h2 := E.grad_le ht
  unfold Data.grad at *
  have hv : j.y ≤ t := le_of_sq_le_sq (by nlinarith) ht.le
  constructor
  · exact (sq_le_sq₀ hy.le ht.le).mp (by nlinarith)
  · nlinarith [sq_nonneg (t-j.y), sq_nonneg j.x]

def inflation (C : ℝ) := 4*C*(1+C)

theorem tail_control {a C : ℝ} (ha : 0 < a) (hc : 1 ≤ C) (hy : a ≤ y)
    (ht : y ≤ t) (h : (t^2-y^2)*y ≤ C*a^3) :
    (t^2-y^2)*t ≤ C*(1+C)*a^3 := by
  have hy' := ha.trans_le hy
  have hc' : 0 < C := by linarith
  have h1 : t^2-y^2 ≤ C*y^2 := by
    apply (mul_le_mul_iff_left₀ hy').mp
    exact h.trans (by rw [mul_assoc, ← pow_succ]; gcongr)
  have h2 : t ≤ (1+C)*y := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (C*y), mul_pos hc' (sq_pos_of_pos hy')]
  calc
    _ ≤ (t^2-y^2)*((1+C)*y) := mul_le_mul_of_nonneg_left h2 (by nlinarith)
    _ = (1+C)*((t^2-y^2)*y) := by ring
    _ ≤ (1+C)*(C*a^3) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem Expansion.error (E : Expansion t y j) {a C : ℝ}
    (ha : 0 < a) (hc : 1 ≤ C) (hy : a ≤ y) (ht : 0 < t)
    (tail : (t^2-y^2)*y ≤ C*a^3) :
    y ≤ t ∧ (t-y)*t ≤ inflation C*a^2 ∧
    ∃ e, j.grad = (1-e)*t^2 ∧ 0 ≤ e ∧ e ≤ 1 ∧ e*t^3 ≤ inflation C*a^3 := by
  obtain ⟨hyt,hd⟩ := E.deficit ht (ha.trans_le hy)
  have hctrl := tail_control ha hc hy hyt tail
  have hC : C ≤ inflation C := by unfold inflation; nlinarith
  have hsq : t^2-y^2 ≤ C*a^2 := by
    apply (mul_le_mul_iff_left₀ ha).mp
    calc
      _ ≤ (t^2-y^2)*y := mul_le_mul_of_nonneg_left hy (by nlinarith)
      _ ≤ _ := by linarith
  refine ⟨hyt, by nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg a)], ?_⟩
  refine ⟨(t^2-j.grad)/t^2, ?_, div_nonneg (sub_nonneg.mpr (E.grad_le ht)) (sq_nonneg _), ?_, ?_⟩
  · field_simp
    ring
  · apply (div_le_iff₀ (by positivity)).mpr
    unfold Data.grad
    nlinarith
  · rw [show (t^2-j.grad)/t^2*t^3 = (t^2-j.grad)*t by field_simp]
    unfold inflation
    linarith [mul_le_mul_of_nonneg_right hd ht.le]

end Fill

