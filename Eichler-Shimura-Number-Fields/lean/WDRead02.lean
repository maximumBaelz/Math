import ESSmooth

/-! Tame monodromy and transfer to the complex local parameter. -/
noncomputable section
open Matrix CharactersWithLocalConditions WeilDeligneTheory
open scoped Classical
set_option maxHeartbeats 1600000
namespace NumberFieldES.Conductor

variable {k : Fld} {P : Ideal Zb} {ℓ : ℕ} [Fact ℓ.Prime]

private theorem exp_dim_two {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin 2) (Fin 2) K} (ha : IsNilpotent A) (t : K) :
    IsNilpotent.exp (t • A) = 1 + t • A := by
  have hn : IsNilpotent (Matrix.toLinAlgEquiv' A) := ha.map Matrix.toLinAlgEquiv'
  have h2 : A ^ 2 = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_pow, map_zero]
    simpa [hn.charpoly_eq_X_pow_finrank] using (Matrix.toLinAlgEquiv' A).aeval_self_charpoly
  have h2' : (t • A) ^ 2 = 0 := by rw [smul_pow, h2, smul_zero]
  simp [IsNilpotent.exp_eq_sum h2', Finset.sum_range_succ]

theorem inertia_formula {r : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)}
    {V : WeilDeligneRep₂ k P (PadicAlgCl ℓ) 2}
    (h : IsAttachedWeilDeligne k P r V)
    (hf : ∀ g ∈ LocalInertiaGroup k P, ∃ n : ℕ, 0 < n ∧ r g ^ n = 1)
    (hm : ∀ g ∈ LocalInertiaGroup k P, ∀ n : ℕ, r (g ^ n) = r g ^ n) :
    V.N = 0 ∧ ∀ w : WW k P, w.val ∈ LocalInertiaGroup k P → V.ρ w = r w := by
  obtain ⟨F,t,hF,⟨ht,_,s,hs,hs'⟩,e⟩ := h
  let I := LocalInertiaGroup k P
  let w : WW k P := ⟨s, inertia_mem_WW F hF s hs⟩
  obtain ⟨m,hm',hv⟩ := smooth_power V w hs
  obtain ⟨n,hn,hr⟩ := hf s hs
  have hp (a : ℕ) : t (s ^ a) = (a : PadicAlgCl ℓ) * t s := by
    induction a with
    | zero =>
      have he := ht 1 I.one_mem 1 I.one_mem
      simp at he
      simp [he]
    | succ a ih =>
      rw [pow_succ, ht _ (I.pow_mem hs a) s hs, ih, Nat.cast_succ, add_mul, one_mul]
  have hpos : 0 < m * n := Nat.mul_pos hm' hn
  have htn : t (s ^ (m*n)) ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hs'
  have hw (a : ℕ) : (w ^ a).val = s ^ a := Subgroup.coe_pow _ w a
  have hpow : V.ρ (w ^ (m*n)) = 1 := by rw [pow_mul, map_pow, hv, one_pow]
  have hpow' : r (s ^ (m*n)) = 1 := by rw [hm s hs, Nat.mul_comm m n, pow_mul, hr, one_pow]
  have he := e 0 (s^(m*n)) (I.pow_mem hs _) (w^(m*n)) (by rw [hw, zpow_zero, one_mul])
  rw [hw, hpow', hpow, one_mul, exp_dim_two V.nil] at he
  have hz : V.N = 0 := (smul_eq_zero.mp (add_left_cancel (he.symm.trans (add_zero _).symm))).resolve_left htn
  refine ⟨hz, fun u hu ↦ ?_⟩
  simpa [hz, IsNilpotent.exp_zero] using (e 0 u hu u (by simp)).symm

theorem transfer {V : WeilDeligneRep₂ k P (PadicAlgCl ℓ) 2}
    {U : WeilDeligneRep₂ k P ℂ 2} {i : ℂ →+* PadicAlgCl ℓ}
    (iso : V.Iso (U.map i)) (hn : V.N = 0)
    (hc : ∀ u w : WW k P, u.val ∈ LocalInertiaGroup k P → w.val ∈ LocalInertiaGroup k P →
      V.ρ u * V.ρ w = V.ρ w * V.ρ u)
    (hd : ∀ w : WW k P, w.val ∈ LocalInertiaGroup k P → (V.ρ w).det = 1) :
    U.N = 0 ∧ (∀ u w : WW k P, u.val ∈ LocalInertiaGroup k P → w.val ∈ LocalInertiaGroup k P →
      U.ρ u * U.ρ w = U.ρ w * U.ρ u) ∧
      ∀ w : WW k P, w.val ∈ LocalInertiaGroup k P → (U.ρ w).det = 1 := by
  obtain ⟨X,e,f⟩ := iso
  have inj : Function.Injective (i.mapMatrix : Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
    intro A B h
    ext j k
    exact i.injective (congrArg (fun M => M j k) h)
  refine ⟨?_,?_,?_⟩
  · apply inj
    rw [map_zero]
    apply X.isUnit.mul_left_inj.mp
    change _ = i.mapMatrix U.N * X.val at e
    simpa [hn] using e.symm
  · intro u w hu hw
    apply inj
    rw [map_mul, map_mul]
    change (U.map i).ρ u * (U.map i).ρ w = (U.map i).ρ w * (U.map i).ρ u
    apply X.isUnit.mul_left_inj.mp
    rw [Matrix.mul_assoc, ← f, ← Matrix.mul_assoc, ← f, Matrix.mul_assoc, hc u w hu hw,
      Matrix.mul_assoc ((U.map i).ρ w), ← f, ← Matrix.mul_assoc ((U.map i).ρ w), ← f, Matrix.mul_assoc]
  · intro u hu
    have hh := congrArg Matrix.det (f u)
    rw [det_mul, det_mul, hd u hu, mul_one] at hh
    change _ = (i.mapMatrix (U.ρ u)).det * _ at hh
    apply i.injective
    rw [map_one, RingHom.map_det]
    exact mul_right_cancel₀ (Units.ne_zero X.det) (hh.symm.trans (one_mul _).symm)

end NumberFieldES.Conductor
#print axioms NumberFieldES.Conductor.transfer
#print axioms NumberFieldES.Conductor.inertia_formula
