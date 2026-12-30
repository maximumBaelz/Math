import ESPowerTests

/-! A power in the completion yields a root after reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NumberFieldES.Wang
open NumberField Filter Topology IsDedekindDomain
open WeilDeligneTheory (principalIdele₄)
open NumberFieldES.GoodReduction (Place)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem approx_root (v : Place K) {t : 𝓞 K} (hn : 0 < N) {b : v.adicCompletion K}
    (hb : b ^ N = FinitePlace.embedding v (algebraMap (𝓞 K) K t)) :
    ∃ a d : 𝓞 K, d ∉ v.asIdeal ∧ a ^ N - t * d ^ N ∈ v.asIdeal := by
  let U := {z : v.adicCompletion K | ‖z ^ N - FinitePlace.embedding v (algebraMap (𝓞 K) K t)‖ < 1}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hn' : U.Nonempty := ⟨b,by simp [U,hb]⟩
  obtain ⟨x,hx⟩ := (v.denseRange_algebraMap K).exists_mem_open ho hn'
  change ‖FinitePlace.embedding v x ^ N - FinitePlace.embedding v (algebraMap (𝓞 K) K t)‖ < 1 at hx
  rw [← map_pow,←map_sub,FinitePlace.norm_embedding',NNReal.coe_lt_one,
    WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)] at hx
  have hx' : v.valuation K x ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg zero_le hn.ne').mp
    rw [← map_pow]
    have he := (v.valuation K).map_add (x ^ N - algebraMap (𝓞 K) K t) (algebraMap (𝓞 K) K t)
    rw [sub_add_cancel] at he
    exact he.trans (max_le hx.le (v.valuation_le_one (K := K) t))
  obtain ⟨a,d,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx'
  refine ⟨a,d.val,d.property,?_⟩
  rw [←v.valuation_lt_one_iff_mem (K := K)]
  let j := algebraMap (𝓞 K) K
  change v.valuation K (j (a ^ N - t * d.val ^ N)) < 1
  change x * j d.val = j a at he
  rw [map_sub j,map_mul j,map_pow j,map_pow j,←he,mul_pow,←sub_mul,map_mul]
  exact (mul_le_of_le_one_right zero_le (by
    rw [map_pow]
    exact pow_le_one₀ zero_le (v.valuation_le_one (K := K) d.val))).trans_lt hx


end NumberFieldES.Wang

