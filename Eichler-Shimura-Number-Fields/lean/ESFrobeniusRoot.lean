import Challenge
/-! A primitive residue root gives a full Frobenius orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open PadicHodge MainClauses.ArithmeticGeometry.Ring
open scoped Classical
namespace NumberFieldES.PhiDescent

variable {p f : ℕ} [Fact p.Prime] {g : Γ p} {a : Qp p}

lemma abs_unit (hf : 0 < f) (ha : a ^ (p^f - 1) = 1) : ‖a‖ = 1 :=
  (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,Nat.sub_pos_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt hf.ne'),ha⟩).norm_eq_one

lemma congr_one (hf : 0 < f) (ha : a ^ (p^f - 1) = 1) (h : ‖a - 1‖ < 1) :
    a = 1 := by
  have hu := abs_unit hf ha
  have ht (n : ℕ) : ‖a^n - 1‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', show a * a^n - 1 = a * (a^n - 1) + (a - 1) from by ring]
      refine (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ?_ h)
      rw [norm_mul,hu,one_mul]
      exact ih
  have hs (n : ℕ) : ‖(∑ i ∈ Finset.range n, a^i) - n‖ < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ,add_sub_add_comm]
      exact (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt ih (ht n))
  by_contra hn
  have hpow : a ^ (p^f) = a := by
    have hpf : 0 < p^f := pow_pos (Fact.out : p.Prime).pos _
    calc
      _ = a ^ (p^f - 1 + 1) := by rw [Nat.sub_add_cancel hpf]
      _ = a := by rw [pow_succ,ha,one_mul]
  have hsum : (∑ i ∈ Finset.range (p^f), a^i) = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,hpow,one_mul]
  have hps : ‖((p^f : ℕ) : Qp p)‖ < 1 := by
    rw [Nat.cast_pow,norm_pow]
    apply pow_lt_one₀ (norm_nonneg _) _ hf.ne'
    simpa using (show ‖algebraMap ℚ_[p] (Qp p) (p : ℚ_[p])‖ < 1 by
      rw [norm_algebraMap,norm_one,mul_one]; exact Padic.norm_p_lt_one (p := p))
  have bad := (PadicAlgCl.isNonarchimedean p _ _).trans_lt (max_lt (hs (p^f)) hps)
  rw [sub_add_cancel,hsum,norm_one] at bad
  exact lt_irrefl _ bad

lemma on_root {i : ℕ} (hf : 0 < f) (ha : a ^ (p^f - 1) = 1) (hg : HasDegree g i 0) :
    g a = a ^ (p^i) := by
  have hu := abs_unit hf ha
  have hh := hg a hu.le
  rw [pow_zero,pow_one] at hh
  have h0 : a ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  rw [← div_eq_one_iff_eq (pow_ne_zero _ h0)]
  refine congr_one (p := p) (f := f) hf ?_ ?_
  · rw [div_pow, ← map_pow, pow_right_comm a (p^i),ha,map_one,one_pow,div_one]
  · rw [div_sub_one (pow_ne_zero _ h0),norm_div,norm_pow,hu,one_pow,div_one]
    exact hh

lemma full_orbit (hf : 0 < f) (ha : IsPrimitiveRoot a (p^f - 1)) (hg : HasDegree g 1 0)
    {L : PadicCoeffField p} (hl : a ∈ L) :
    a ∈ unramifiedPart L ∧ (g ^ f) a = a ∧
    ∀ i : ℕ, 0 < i → i < f → (g ^ i) a ∈ L ∧ (g ^ i) a ≠ a := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hgi (i : ℕ) : (g^i) a = a^(p^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply, ih,map_pow,on_root hf ha.pow_eq_one hg,
        ← pow_mul,pow_succ' p i,pow_one]
  refine ⟨⟨hl, ?_⟩,?_,?_⟩
  · change a ∈ IntermediateField.fixedField (Subgroup.closure {g : Γ p | HasDegree g 0 0})
    rw [IntermediateField.mem_fixedField_iff]
    intro t ht
    induction ht using Subgroup.closure_induction with
    | mem t ht => simpa using on_root hf ha.pow_eq_one (show HasDegree t 0 0 from ht)
    | one => rfl
    | mul x y _ _ hx hy => rw [AlgEquiv.mul_apply,hy,hx]
    | inv x _ hx =>
      change x.symm a = a
      apply x.injective
      rw [x.apply_symm_apply,hx]
  · rw [hgi]
    calc
      _ = a ^ (p^f - 1 + 1) := by rw [Nat.sub_add_cancel (pow_pos (by omega : 0 < p) _)]
      _ = a := by rw [pow_succ,ha.pow_eq_one,one_mul]
  · intro i hi hif
    rw [hgi]
    refine ⟨pow_mem hl (p^i), ?_⟩
    have hti := one_lt_pow₀ hp hi.ne'
    have htf : p^i < p^f := Nat.pow_lt_pow_right hp hif
    intro he
    have h0 : a ≠ 0 := ha.ne_zero (by omega)
    have hpow : a ^ (p^i-1) = 1 := by
      apply mul_right_cancel₀ h0
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p^i),he,one_mul]
    exact (not_le.mpr (by omega : p^i - 1 < p^f - 1))
      (Nat.le_of_dvd (by omega) ((ha.pow_eq_one_iff_dvd _).mp hpow))

end NumberFieldES.PhiDescent
#print axioms NumberFieldES.PhiDescent.full_orbit
