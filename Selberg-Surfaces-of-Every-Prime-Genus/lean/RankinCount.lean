import RankinFactors

/-!
# Evaluation of the arithmetic factor of the hexagonal minimum

This closes the finite representation count, hence the hexagonal series
evaluation.  The only input of `rankinValue_of_minimal` is the geometric
minimization theorem for the unrestricted form.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace Fill.Surface
namespace Rankin
open Rows

variable {p n : ℕ}

lemma multiples_image (hp : p.Prime) (hd : p ∣ n) :
    multiples p n = enlarge p '' shell (n/p) := by
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left m hp.pos]
  ext v
  constructor
  · rintro ⟨hv,hh⟩
    obtain ⟨u,rfl⟩ := enlarged_iff.mpr hh
    rw [mem_shell,norm_enlarge] at hv
    exact ⟨u,mul_left_cancel₀ hp.ne_zero (mul_left_cancel₀ hp.ne_zero hv),rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨by rw [mem_shell,norm_enlarge,mem_shell.mp hu],enlarged_iff.mp ⟨u,rfl⟩⟩

lemma multiples_empty (hp : p.Prime) (hd : ¬p ∣ n) : multiples p n = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro v ⟨hv,hh⟩
  obtain ⟨u,rfl⟩ := enlarged_iff.mpr hh
  rw [mem_shell,norm_enlarge] at hv
  exact hd ⟨normIndex u,(mul_left_cancel₀ hp.ne_zero hv).symm⟩

lemma count_multiples (hp : p.Prime) (n : ℕ) :
    ((multiples p n).ncard : ℝ) = shiftDown p count n := by
  by_cases hd : p ∣ n
  · rw [multiples_image hp hd,ncard_image_of_injective _ (enlarge_inj hp)]
    simp [shiftDown,hd,count,reps_eq]
  · simp [multiples_empty hp hd,shiftDown,hd]

lemma count_inert (hp : p.Prime) (h2 : p % 3 = 2) (n : ℕ) :
    count (p*n) = shiftDown p count n := by
  have he : shell (p*n) = multiples p n := by
    ext v
    refine ⟨fun hv => ⟨hv,?_⟩,And.left⟩
    have hd : p ∣ normIndex v := by rw [mem_shell.mp hv]; exact dvd_mul_right _ _
    exact inert_pair hp h2 (norm_zero_mod hd)
  rw [← count_multiples hp n,← he,count,reps_eq]

lemma count_split (hp : p.Prime) (h1 : p % 3 = 1) (n : ℕ) :
    count (p*n) + shiftDown p count n = 2 * count n := by
  obtain ⟨a,ha⟩ := split_norm hp h1
  have hb := (norm_bar a).trans ha
  have hc := ncard_union_add_ncard_inter _ _
    ((shell_finite n).image (times a)) ((shell_finite n).image (times (bar a)))
  rw [shell_union hp ha, shell_inter hp ha (by omega),
    ncard_image_of_injective _ (times_inj hp ha),
    ncard_image_of_injective _ (times_inj hp hb)] at hc
  rw [← count_multiples hp n, two_mul, count, count, reps_eq, reps_eq]
  exact_mod_cast hc

lemma count_ramified (n : ℕ) : count (3*n) = count n := by
  have hi := times_inj (by decide : Nat.Prime 3)
    (by norm_num [normIndex] : normIndex (1,1) = 3)
  rw [count,count,reps_eq,reps_eq,← ramified_shell,ncard_image_of_injective _ hi]

theorem count_law : LocalLaw count := by
  intro p hp n _
  have h : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h with h|h|h
  · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have he : 3 = p := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide)
    subst p
    norm_num [chi, count_ramified]
  · norm_num [chi,h]
    exact count_split hp h n
  · norm_num [chi,h]
    linarith [count_inert hp h n]

theorem representation_count : RepresentationCount := representation_of_law count_law

theorem hexagonal_value : HexagonalValue := hexagonal_of_count representation_count

end Rankin

theorem rankinValue_of_minimal (hmin : Rankin.Minimal) : RankinValue :=
  rankinValue_of_epstein hmin Rankin.hexagonal_value

end Fill.Surface
