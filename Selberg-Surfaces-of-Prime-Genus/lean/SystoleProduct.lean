import SystoleTrace

/-!
# The discriminant progression in the paper

The smaller modulus 8 ∏_{3 ≤ t ≤ T} (t² − 4) suffices. Each relevant
discriminant divides p−1 and so is nonzero modulo p. The extra bound
p > T² and the factorial modulus are unnecessary here.
-/

set_option autoImplicit false
noncomputable section
open Matrix Real UpperHalfPlane Filter
open scoped MatrixGroups
namespace Selberg

def discriminantModulus (T : ℕ) := 8 * ∏ t ∈ Finset.Icc 3 T, (t^2 - 4)

lemma discriminantModulus_pos (T : ℕ) : 0 < discriminantModulus T := by
  apply Nat.mul_pos (by decide : 0 < 8)
  apply Finset.prod_pos
  intro t ht
  have h := (Finset.mem_Icc.mp ht).1
  exact Nat.sub_pos_of_lt (by nlinarith)

theorem discriminant_prime (B T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ 13 < p ∧ p ≡ 1 [MOD discriminantModulus T] := by
  obtain ⟨p,hp,hb,hm⟩ :=
    Nat.exists_prime_gt_modEq_one (B+13) (discriminantModulus_pos T).ne'
  exact ⟨p,hp,by omega,by omega,hm⟩

variable {p T : ℕ} {Γ : Lattice}

lemma product_escape [Fact p.Prime] (hp : 13 < p)
    (hm : p ≡ 1 [MOD discriminantModulus T]) {t : ℤ} (w : LocalUnit p t)
    (ht : 2 < |t|) : (T : ℤ) < |t| := by
  by_contra! h
  have habs := Int.natCast_natAbs t
  have hmem : t.natAbs ∈ Finset.Icc 3 T := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let d := t.natAbs^2 - 4
  have hsq : 4 < t.natAbs^2 := by nlinarith [(Finset.mem_Icc.mp hmem).1]
  have hd : d ∣ discriminantModulus T := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun n : ℕ => n^2-4) hmem) _
  have ed : (d : ℤ) = t^2 - 4 := by
    unfold d
    rw [Nat.cast_sub hsq.le, Nat.cast_pow, Int.natCast_natAbs,
      sq_abs, Nat.cast_ofNat]
  have he : p ≡ 1 [MOD d] := hm.of_dvd hd
  have hd' : d ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp he.symm
  have hlt : d < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < p-1) hd') (by omega)
  have hn : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hsq) hlt)
  have hs := square_mod_prime (hm.of_dvd (dvd_mul_right 8 _)) d he
  have e : (d : ZMod p) = (t : ZMod p)^2 - 4 := by
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) ed
  rw [e] at hs hn
  obtain ⟨r,hr⟩ := lift_of_discriminant (by omega : 2 < p) t hs hn
  have hbig : 4 < t^2 := by nlinarith [sq_abs t]
  exact hbig.ne' (trace_sq_of_root w r hr)

theorem order_systole_product (hp : 13 < p)
    (hm : p ≡ 1 [MOD discriminantModulus T])
    (hΓ : orderFamily 13 p Γ) (cl : ClosedSurface Γ) :
    2 * arcosh (((T:ℝ)+1)/2) ≤ systole Γ := by
  let _ : Fact p.Prime := ⟨hΓ.2.1⟩
  obtain ⟨g,z,hne,he,_⟩ := Sys.shortest cl
  obtain ⟨t,ht,⟨w⟩,ht2⟩ :=
    nonscalar_integral_trace order_trace order_faithful hΓ g z hne
  have hbig := product_escape hp hm w ht2
  rw [he]
  apply traceLength_of_floor g z (T := T)
  rw [ht]
  exact_mod_cast (show (T:ℤ)+1 ≤ |t| by omega)

theorem traceLength_tendsto : Tendsto (fun n : ℕ => traceLength (n+3)) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro B
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * cosh (|B|/2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h : cosh (|B|/2) ≤ (((n+3 : ℕ):ℝ)+1)/2 := by push_cast; linarith
  have hh := (Real.arcosh_le_arcosh (Real.cosh_pos (|B|/2))
    (by positivity : 0 < (((n+3 : ℕ):ℝ)+1)/2)).mpr h
  rw [Real.arcosh_cosh (by positivity)] at hh
  unfold traceLength
  linarith [le_abs_self B]

end Selberg
