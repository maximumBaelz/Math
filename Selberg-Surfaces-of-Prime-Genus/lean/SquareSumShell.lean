import RankinRows

/-! A finite square shell estimate for the Epstein series at i. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface.Rankin.SquareShell

open Finset UpperHalfPlane Rows

def box (n : ℕ) : Finset Row :=
  Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n

def shell (n : ℕ) := box (n+1) \ box n

def corners (n : ℕ) : Finset Row :=
  let a : ℤ := ↑(n+1)
  ({a,-a} : Finset ℤ) ×ˢ ({a,-a} : Finset ℤ)

variable {n : ℕ} {v : Row}

lemma mem_box : v ∈ box n ↔ v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n := by
  rw [box,mem_product,mem_Icc,mem_Icc]
  omega

lemma box_mono (n : ℕ) : box n ⊆ box (n+1) := by
  intro v hv
  rw [mem_box] at hv ⊢
  omega

lemma card_box (n : ℕ) : (box n).card = (2*n+1)^2 := by
  rw [box,card_product,Int.card_Icc,← sq]
  congr 1
  omega

lemma card_shell (n : ℕ) : (shell n).card = 8*(n+1) := by
  have h := card_sdiff_add_card_eq_card (box_mono n)
  rw [card_box,card_box] at h
  exact Nat.add_right_cancel (h.trans (by ring))

lemma card_corners (n : ℕ) : (corners n).card = 4 := by
  have h : (↑(n+1) : ℤ) ≠ -↑(n+1) := by omega
  rw [corners,card_product,card_pair h]

lemma mem_corners : v ∈ corners n ↔ v.1.natAbs = n+1 ∧ v.2.natAbs = n+1 := by
  simp only [corners,mem_product,mem_insert,mem_singleton]
  omega

lemma corners_subset (n : ℕ) : corners n ⊆ shell n := by
  intro v hv
  rw [mem_corners] at hv
  simp only [shell,mem_sdiff,mem_box]
  omega

lemma kernel_I (v : Row) : kernel I v =
    1 / ((v.1.natAbs:ℝ)^2 + (v.2.natAbs:ℝ)^2)^2 := by
  simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  simp [kernel,Complex.normSq_apply,pow_two,add_comm]

lemma kernel_le (hv : v ∈ shell n) : kernel I v ≤ fourth n := by
  simp only [shell,mem_sdiff,mem_box] at hv
  have hs : (↑(n+1) : ℝ)^2 ≤ (v.1.natAbs:ℝ)^2 + (v.2.natAbs:ℝ)^2 := by
    rcases (show v.1.natAbs = n+1 ∨ v.2.natAbs = n+1 by omega) with h | h
    · rw [h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [h]
      exact le_add_of_nonneg_left (sq_nonneg _)
  rw [kernel_I,fourth,show (4:ℕ) = 2*2 by decide,pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (sq_nonneg _) hs _)

/-- Retain the factor 1/4 at the four corners of each shell. -/
lemma kernel_corner (hv : v ∈ corners n) : kernel I v = fourth n / 4 := by
  obtain ⟨hc,hd⟩ := mem_corners.mp hv
  rw [kernel_I,hc,hd,fourth,← two_mul,mul_pow,← pow_mul]
  ring

lemma shell_bound (n : ℕ) :
    ∑ v ∈ shell n, kernel I v ≤ (5 + 8*(n:ℝ)) * fourth n := by
  have hc : ((shell n \ corners n).card : ℝ) + 4 = 8 * ((n:ℝ)+1) := by
    have h := card_sdiff_add_card_eq_card (corners_subset n)
    rw [card_corners,card_shell] at h
    exact_mod_cast h
  rw [← sum_sdiff (corners_subset n)]
  calc
    _ ≤ (∑ _v ∈ shell n \ corners n, fourth n) + ∑ _v ∈ corners n, fourth n / 4 :=
      add_le_add (sum_le_sum fun _ hv => kernel_le (mem_sdiff.mp hv).1)
        (sum_le_sum fun _ hv => (kernel_corner hv).le)
    _ = _ := by
      rw [sum_const,sum_const,card_corners,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
      linear_combination fourth n * hc

lemma box_bound (n : ℕ) :
    ∑ v ∈ box n, kernel I v ≤ ∑ j ∈ range n, (5 + 8*(j:ℝ)) * fourth j := by
  induction n with
  | zero =>
    have h : box 0 = {0} := by
      ext ⟨a,b⟩
      simp [mem_box,Prod.ext_iff]
    simp [h]
  | succ n ih =>
    rw [← sum_sdiff (box_mono n),sum_range_succ,add_comm]
    exact add_le_add ih (shell_bound n)

lemma box_contains (s : Finset Row) : ∃ n : ℕ, 6 ≤ n ∧ s ⊆ box n := by
  let f (v : Row) := max v.1.natAbs v.2.natAbs
  refine ⟨max 6 (s.sup f),le_max_left _ _,?_⟩
  intro v hv
  rw [mem_box]
  exact max_le_iff.mp ((le_sup (f := f) hv).trans (le_max_right _ _))

end Fill.Surface.Rankin.SquareShell
