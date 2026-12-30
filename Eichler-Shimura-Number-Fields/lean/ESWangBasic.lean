import Mathlib
/-! Finiteness modulo powers for units, and extracting powers in fractional ideals. -/
noncomputable section
open scoped nonZeroDivisors
open NumberField IsDedekindDomain
namespace NumberFieldES.Wang

theorem finite_units (K : Type) [Field K] [NumberField K] (N : ℕ) (hN : N ≠ 0) :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom N : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) :=
  letI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 K)ˣ hN)

theorem fractional_root (K : Type) [Field K] [NumberField K] (N : ℕ) (hN : N ≠ 0)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hI : ∀ v : HeightOneSpectrum (𝓞 K), (N : ℤ) ∣ FractionalIdeal.count K v I.val) :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, J ^ N = I := by
  classical
  choose a ha using hI
  let f : HeightOneSpectrum (𝓞 K) → FractionalIdeal (𝓞 K)⁰ K :=
    fun v => (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ a v
  have hf : Function.HasFiniteMulSupport f := by
    apply (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I.val)).subset
    intro v hv h
    rw [ha v] at h
    have he := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hN)
    exact hv (by simp [f, he])
  let J := ∏ᶠ v, f v
  have hJ : J ^ N = I.val := by
    unfold J
    rw [finprod_pow hf,
      ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K I.ne_zero]
    apply finprod_congr
    intro v
    dsimp [f]
    rw [ha v, mul_comm (N : ℤ), zpow_mul, zpow_natCast]
  have hnz : J ≠ 0 := by
    intro he
    rw [he, zero_pow hN] at hJ
    exact I.ne_zero hJ.symm
  exact ⟨Units.mk0 J hnz, Units.ext ((Units.val_pow_eq_pow_val _ _).trans hJ)⟩
end NumberFieldES.Wang
#print axioms NumberFieldES.Wang.finite_units
#print axioms NumberFieldES.Wang.fractional_root