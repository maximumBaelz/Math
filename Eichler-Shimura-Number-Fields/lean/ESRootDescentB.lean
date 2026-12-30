import Mathlib

/-! Descent of a root from pointwise fixed roots. The factor e acts on
both the translation and the correction. This is essential when e = 2. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace NumberFieldES.Wang
variable {K : Type} [Field K] [CharZero K] {N : ℕ} [NeZero N]
local notation "Ω" => AlgebraicClosure K

omit [CharZero K] in
private theorem root_add {ζ : Ω} (hz : IsPrimitiveRoot ζ N) (i j : ZMod N) :
    ζ ^ (i+j).val = ζ^i.val * ζ^j.val := by
  have h : ((i.val+j.val : ℕ) : ZMod N) = i+j := by simp
  conv => lhs; rw [← h, ZMod.val_natCast]
  rw [← pow_add]
  simpa only [← hz.eq_orderOf] using pow_mod_orderOf ζ (i.val+j.val)

omit [CharZero K] in
private theorem root_mul {ζ : Ω} (hz : IsPrimitiveRoot ζ N) (i j : ZMod N) :
    ζ ^ (i*j).val = (ζ^i.val)^j.val := by
  have h : ((i.val*j.val : ℕ) : ZMod N) = i*j := by simp
  conv => lhs; rw [← h, ZMod.val_natCast]
  rw [← pow_mul]
  simpa only [← hz.eq_orderOf] using pow_mod_orderOf ζ (i.val*j.val)

omit [CharZero K] in
private theorem root_nsmul {ζ : Ω} (hz : IsPrimitiveRoot ζ N) (i : ZMod N) (e : ℕ) :
    ζ ^ ((e : ZMod N)*i).val = (ζ^i.val)^e := by
  have h : ((i.val*e : ℕ) : ZMod N) = e*i := by simp [mul_comm]
  conv => lhs; rw [← h, ZMod.val_natCast]
  rw [← pow_mul]
  simpa only [← hz.eq_orderOf] using pow_mod_orderOf ζ (i.val*e)

def AffineDescent (K : Type) [Field K] (N e : ℕ) [NeZero N] : Prop :=
  ∀ (χ : Gal(AlgebraicClosure K/K) →* (ZMod N)ˣ)
    (b : Gal(AlgebraicClosure K/K) → ZMod N),
    (∀ g h, b (g*h) = b g + (χ g).val * b h) →
    (∀ g, ∃ i, b g = i - (χ g).val * i) →
    ∃ i, ∀ g, (e : ZMod N) * b g = (e : ZMod N) * (i - (χ g).val * i)

theorem descent_of_fixed_roots (u : Kˣ) {n e : ℕ} (he : N = e*n)
    (ha : AffineDescent K N e)
    (hf : ∀ g : Gal(AlgebraicClosure K/K), ∃ z : Ω,
      z^N = algebraMap K Ω u.val ∧ g z = z) :
    ∃ y : Kˣ, y^n = u := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω u.val)
    (NeZero.pos N)
  have hu : algebraMap K Ω u.val ≠ 0 := (map_ne_zero (algebraMap K Ω)).mpr u.ne_zero
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne N)] at hx
    exact hu hx.symm
  let χ := hζ.autToPow K
  have act (g : Gal(AlgebraicClosure K/K)) (i : ZMod N) :
      g (ζ^i.val) = ζ ^ ((χ g).val * i).val := by
    rw [map_pow,root_mul hζ]
    exact congrArg (· ^ i.val) (hζ.autToPow_spec K g).symm
  have byRoot (y : Ω) (hy : y^N = algebraMap K Ω u.val) :
      ∃ i : ZMod N, y = ζ^i.val * x := by
    obtain ⟨a,_,h⟩ := hζ.eq_pow_of_pow_eq_one (show (y/x)^N = 1 by rw [div_pow,hy,hx,div_self hu])
    refine ⟨a,?_⟩
    rw [ZMod.val_natCast,show ζ^(a%N) = ζ^a by
      have hi := pow_mod_orderOf ζ a
      rwa [← hζ.eq_orderOf] at hi, h,div_mul_cancel₀ _ hx0]
  have inj (i j : ZMod N) (h : ζ^i.val*x = ζ^j.val*x) : i = j :=
    ZMod.val_injective N (hζ.pow_inj i.val_lt j.val_lt (mul_right_cancel₀ hx0 h))
  choose b hb using (fun g : Gal(AlgebraicClosure K/K) => byRoot (g x)
    (by rw [← map_pow,hx,g.commutes]))
  have cocycle (g h : Gal(AlgebraicClosure K/K)) : b (g*h) = b g + (χ g).val*b h := by
    apply inj
    rw [← hb,root_add hζ]
    change g (h x) = _
    rw [hb h, map_mul, act, hb g]
    ring
  have each (g : Gal(AlgebraicClosure K/K)) : ∃ i, b g = i - (χ g).val * i := by
    obtain ⟨y,hy,hgy⟩ := hf g
    obtain ⟨i,rfl⟩ := byRoot y hy
    refine ⟨i,eq_sub_of_add_eq (inj _ _ ?_)⟩
    rw [map_mul,act,hb] at hgy
    rw [root_add hζ,mul_comm (ζ^(b g).val),mul_assoc]
    exact hgy
  obtain ⟨i,hi⟩ := ha χ b cocycle each
  let z := (ζ^i.val*x)^e
  have fixed (g : Gal(AlgebraicClosure K/K)) : g z = z := by
    have hi' : (e : ZMod N) * ((χ g).val * i + b g) = e*i := by
      rw [mul_add,hi g]
      ring
    unfold z
    rw [map_pow,map_mul,act,hb,← mul_assoc,← root_add hζ,mul_pow,
      ← root_nsmul hζ,hi',root_nsmul hζ,mul_pow]
  obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr fixed)
  have hpow : y^n = u.val := by
    apply (algebraMap K Ω).injective
    rw [map_pow,hy]
    unfold z
    rw [← pow_mul,← he,mul_pow,← pow_mul,mul_comm i.val,pow_mul,hζ.pow_eq_one,one_pow,one_mul,hx]
  have hn : n ≠ 0 := by intro h; rw [h,mul_zero] at he; exact NeZero.ne N he
  have hy0 : y ≠ 0 := by
    intro h
    rw [h,zero_pow hn] at hpow
    exact u.ne_zero hpow.symm
  exact ⟨Units.mk0 y hy0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hpow)⟩

end NumberFieldES.Wang
#print axioms NumberFieldES.Wang.descent_of_fixed_roots
