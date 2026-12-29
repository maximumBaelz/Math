import DomainIndex
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Data.ZMod.QuotientGroup

/-! A trace congruence excludes interior stabilizers and all nontrivial torsion. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface
open CongruenceSubgroup Matrix UpperHalfPlane ModularGroup SpecialLinearGroup
open scoped MatrixGroups
variable {N : ℕ} {g : G}

/-- The determinant improves the modulus from N to N², even for levels 3 and 4. -/
theorem trace_congruence (hg : g ∈ Gamma N) :
    (N : ℤ)^2 ∣ 2 - g.val.trace := by
  obtain ⟨ha, hb, hc, hd⟩ := Gamma_mem.mp hg
  have ha' : (N : ℤ) ∣ g 0 0 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [ha]
  have hd' : (N : ℤ) ∣ g 1 1 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hd]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb hc
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  rw [trace_fin_two, sq, show 2 - (g 0 0 + g 1 1) =
      (g 0 0 - 1) * (g 1 1 - 1) - g 0 1 * g 1 0 by linarith]
  exact dvd_sub (mul_dvd_mul ha' hd') (mul_dvd_mul hb hc)

theorem bounded_trace_eq_two (hn : 2 < N) (hg : g ∈ Gamma N)
    (ht : |g.val.trace| ≤ 2) : g.val.trace = 2 := by
  have h := trace_congruence hg
  have he : 2 - g.val.trace = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    have hl : 9 ≤ N^2 := by nlinarith
    rw [abs_le] at ht
    omega
  omega

theorem no_elliptic_trace (hn : 2 < N) (hg : g ∈ Gamma N) :
    g.val.trace ≠ -1 ∧ g.val.trace ≠ 0 ∧ g.val.trace ≠ 1 := by
  have h := bounded_trace_eq_two hn hg
  rw [abs_le] at h
  omega

private theorem gamma_pos_det (g : G) : (mapGL ℝ g).val.det = 1 :=
  congrArg Units.val (det_mapGL (S := ℝ) g)

theorem not_elliptic_gamma (hn : 2 < N) (hg : g ∈ Gamma N) :
    ¬ (mapGL ℝ g).IsElliptic := by
  intro h
  change (mapGL ℝ g).val.discr < 0 at h
  rw [discr_fin_two, trace_fin_two] at h
  rw [gamma_pos_det g] at h
  change ((g 0 0 : ℝ) + g 1 1)^2 - 4 * 1 < 0 at h
  have ht : g.val.trace ^ 2 - 4 * 1 < (0 : ℤ) := by
    rw [trace_fin_two]; exact_mod_cast h
  have hb : |g.val.trace| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
  rw [bounded_trace_eq_two hn hg hb] at ht
  norm_num at ht

/-- In particular Γ(N) acts freely throughout ℍ, including over the elliptic
    points of the base orbifold. -/
theorem gamma_fixed_eq_one (hn : 2 < N) (hg : g ∈ Gamma N) {z : ℍ} (hz : g • z = z) :
    g = 1 := by
  have hcent : mapGL ℝ g ∈ Subgroup.center _ := by
    by_contra h
    exact not_elliptic_gamma hn hg (isElliptic_of_exists_smul_eq_self (by rw [gamma_pos_det]; simp) h ⟨z,hz⟩)
  obtain ⟨x, hx⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hcent
  have hb : g 0 1 = 0 := by simpa using (congr_fun₂ hx 0 1).symm
  have hc : g 1 0 = 0 := by simpa using (congr_fun₂ hx 1 0).symm
  have had := g.det_coe
  rw [det_fin_two, hc, mul_zero, sub_zero] at had
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with (⟨ha, hd⟩ | ⟨ha, hd⟩)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hb, hc, hd, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
  · have hneg : g = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hb, hc, hd, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    exact (neg_one_not_mem_gamma hn (hneg ▸ hg)).elim

theorem gamma_stabilizer_bot (hn : 2 < N) (z : ℍ) :
    MulAction.stabilizer (Gamma N) z = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact Subtype.ext (gamma_fixed_eq_one hn x.property (z := z) hx)

private theorem sl_trace_rec (g x : G) :
    (g * x).val + (g⁻¹ * x).val = g.val.trace • x.val := by
  have he : g.val + g⁻¹.val = g.val.trace • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coe_inv, adjugate_fin_two, trace_fin_two, add_comm]
  rw [coe_mul, coe_mul, ← add_mul, he, smul_mul_assoc, one_mul]

/-- The maximum absolute upper left entry in a finite cyclic group bounds
    the trace by the recurrence X(gx) + X(g⁻¹x) = tr(g) X(x). -/
theorem sl_finorder_trace_bound (h : IsOfFinOrder g) : |g.val.trace| ≤ 2 := by
  classical
  let : Finite (Subgroup.zpowers g) := h.finite_zpowers
  let := Fintype.ofFinite (Subgroup.zpowers g)
  let f (x : Subgroup.zpowers g) := |(x.val) 0 0|
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hpos : 0 < f x := by
    have h1 : f 1 = 1 := by simp [f]
    exact lt_of_lt_of_le (by rw [h1]; decide) (hx 1 (Finset.mem_univ _))
  let y : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  have hm : |g.val.trace| * f x ≤ 2 * f x := by
    calc
      _ = |(g * x.val) 0 0 + (g⁻¹ * x.val) 0 0| := by
        rw [← Matrix.add_apply, sl_trace_rec, Matrix.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ f (y * x) + f (y⁻¹ * x) := abs_add_le _ _
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (hx _ (Finset.mem_univ _)) (hx _ (Finset.mem_univ _))
  exact le_of_mul_le_mul_right hm hpos

private theorem unipotent_pow (ht : g.val.trace = 2) (n : ℕ) :
    (g ^ n).val - 1 = n • (g.val - 1) := by
  have h := sl_trace_rec g g
  rw [inv_mul_cancel, SpecialLinearGroup.coe_one, ht, two_smul ℤ] at h
  have he : g.val * (g.val - 1) = g.val - 1 := by
    rw [mul_sub, mul_one, ← coe_mul, eq_sub_iff_add_eq.mpr h]
    abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', coe_mul, show g.val * (g ^ n).val - 1 =
        g.val * ((g ^ n).val - 1) + (g.val - 1) by rw [mul_sub, mul_one]; abel,
      ih, mul_smul_comm, he, succ_nsmul]

theorem gamma_torsion_free (hn : 2 < N) (hg : g ∈ Gamma N) (ht : IsOfFinOrder g) :
    g = 1 := by
  obtain ⟨n, hn', he⟩ := ht.exists_pow_eq_one
  have hp := unipotent_pow (bounded_trace_eq_two hn hg (sl_finorder_trace_bound ht)) n
  rw [he, SpecialLinearGroup.coe_one, sub_self, eq_comm] at hp
  apply Subtype.ext
  ext i j
  have heij := congr_fun₂ hp i j
  rw [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_zero_iff_right hn'.ne',
    Matrix.sub_apply, sub_eq_zero] at heij
  exact heij

end Fill.Surface
