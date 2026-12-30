import ESGrunwald

/-!
# Arithmetic criteria for separation of principal powers

Finitely many classes with valuations divisible by N away from S suffice.
For each class not represented by a global n-th power one test place detects it.
The open subgroup used for characters is constructed from these tests.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.Wang
open NumberField Filter Topology IsDedekindDomain
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄ IsLocalIdeleAtFinitePlace)
open NumberFieldES.GoodReduction (Place wangExponent)
variable {K : Type} [Field K] [NumberField K]

def localUnits (v : Place K) : Subgroup (v.adicCompletion K)ˣ where
  carrier := {z | z.val ∈ v.adicCompletionIntegers K ∧ (z⁻¹).val ∈ v.adicCompletionIntegers K}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    exact ⟨mul_mem h₁ h₃, by rw [mul_inv_rev]; exact mul_mem h₄ h₂⟩
  inv_mem' := by
    rintro a ⟨h₁,h₂⟩
    exact ⟨h₂, by rw [inv_inv]; exact h₁⟩

/-- Finiteness of the classes modulo N-th powers with valuations divisible
by N away from S, stated by cancelling each valuation by a local N-th power. -/
def FiniteClasses (S : Finset (Place K)) (N : ℕ) : Prop :=
  ∃ T : Finset Kˣ, ∀ u : Kˣ, (∀ v ∉ S, ∃ b : (v.adicCompletion K)ˣ,
    eval v (principalIdele₄ K u) * b ^ N ∈ localUnits v) →
    ∃ t ∈ T, ∃ y : Kˣ, u = t * y ^ N

/-- The purely multiplicative local-to-global power statement. -/
def DetectsPowers (S : Finset (Place K)) (n : ℕ) : Prop :=
  ∀ u : Kˣ, (∀ v ∉ S, ∃ b : (v.adicCompletion K)ˣ,
    b ^ wangExponent n = eval v (principalIdele₄ K u)) → ∃ y : Kˣ, y ^ n = u

theorem separate_powers {S : Finset (Place K)} {n : ℕ} (hn : n ≠ 0)
    (hf : FiniteClasses S (wangExponent n)) (hd : DetectsPowers S n) :
    PowerSeparation S n := by
  classical
  let N := wangExponent n
  have hN : N ≠ 0 := by unfold N wangExponent; split <;> simp [hn]
  obtain ⟨T,hT⟩ := hf
  let B := T.filter (fun t => ¬ ∃ y : Kˣ, y ^ n = t)
  have wit (t : B) : ∃ v ∉ S, ¬ (∃ b : (v.adicCompletion K)ˣ,
      b ^ N = eval v (principalIdele₄ K t.val)) := by
    by_contra! h
    exact (Finset.mem_filter.mp t.property).2 (hd t.val h)
  choose w hw hbad using wit
  let V : Subgroup (IdeleGroup₄ K) := {
    carrier := {a | (∀ v ∉ S, eval v a ∈ localUnits v) ∧
      ∀ t : B, eval (w t) a ∈ (powMonoidHom N).range}
    one_mem' := by simp; exact fun _ _ => ⟨1,one_pow _⟩
    mul_mem' := by
      rintro a b ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
      exact ⟨fun v hv => by rw [map_mul]; exact mul_mem (h₁ v hv) (h₃ v hv),
        fun t => by rw [map_mul]; exact mul_mem (h₂ t) (h₄ t)⟩
    inv_mem' := by
      rintro a ⟨h₁,h₂⟩
      exact ⟨fun v hv => by rw [map_inv]; exact inv_mem (h₁ v hv),
        fun t => by rw [map_inv]; exact inv_mem (h₂ t)⟩ }
  have hv : IsOpen (V : Set (IdeleGroup₄ K)) := by
    apply V.isOpen_of_mem_nhds (g := 1)
    have ho : IsOpen {a : FiniteAdeleRing (𝓞 K) K | ∀ v, a v ∈ v.adicCompletionIntegers K} :=
      RestrictedProduct.isOpen_forall_mem
        (R := fun v : Place K => v.adicCompletion K)
        (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
        (fun _ => Valued.isOpen_valuationSubring _)
    have h₁ : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ v, a.2.val v ∈ v.adicCompletionIntegers K :=
      (ho.preimage (Units.continuous_val.comp continuous_snd)).mem_nhds (fun v => one_mem _)
    have h₂ : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ v, (a.2⁻¹).val v ∈ v.adicCompletionIntegers K :=
      (ho.preimage (Units.continuous_coe_inv.comp continuous_snd)).mem_nhds (fun v => one_mem _)
    have h₃ : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1, ∀ t : B, eval (w t) a ∈ (powMonoidHom N).range := by
      apply eventually_all.mpr
      intro t
      let v := w t
      have : CharZero (v.adicCompletion K) :=
        charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
      have h : ∀ᶠ a : IdeleGroup₄ K in 𝓝 1,
          (eval v a).val ∈ Set.range (fun b : v.adicCompletion K => b ^ N) := by
        apply (Units.continuous_val.comp (eval_continuous v)).continuousAt
        simpa using (power_neighbourhood (F := v.adicCompletion K) hN)
      filter_upwards [h] with a ha
      obtain ⟨b,hb⟩ := ha
      change b ^ N = (eval v a).val at hb
      have hne : b ≠ 0 := by
        intro he
        rw [he,zero_pow hN] at hb
        exact (eval v a).ne_zero hb.symm
      exact ⟨Units.mk0 b hne, Units.ext ((Units.val_pow_eq_pow_val (Units.mk0 b hne) N).trans hb)⟩
    filter_upwards [h₁,h₂,h₃] with a ha hb hc
    exact ⟨fun v _ => ⟨ha v,hb v⟩,hc⟩
  refine ⟨⟨V,hv⟩,?_,?_⟩
  · intro v hs b a ha
    have he (u : Place K) (hu : u ∉ S) : eval u a = 1 :=
      Units.ext (ha.2.2 u (fun h => hu (h.symm ▸ hs)))
    exact ⟨fun u hu => by rw [he u hu]; exact one_mem _,
      fun t => by rw [he _ (hw t)]; exact one_mem _⟩
  · intro u x hx
    change principalIdele₄ K u * x ^ N ∈ V at hx
    obtain ⟨t,ht,y,hy⟩ := hT u fun v h => ⟨eval v x, by
      have hm := hx.1 v h
      rw [map_mul,map_pow] at hm
      exact hm⟩
    have hp : ∃ z : Kˣ, z ^ n = t := by
      by_contra h
      let r : B := ⟨t, Finset.mem_filter.mpr ⟨ht,h⟩⟩
      apply hbad r
      let v := w r
      obtain ⟨b,hb⟩ := hx.2 r
      change b ^ N = eval v (principalIdele₄ K u * x ^ N) at hb
      change u = t * y ^ N at hy
      rw [hy,map_mul (principalIdele₄ K),map_pow (principalIdele₄ K),mul_assoc,← mul_pow,
        map_mul (eval v),map_pow] at hb
      refine ⟨b / eval v (principalIdele₄ K y * x), ?_⟩
      rw [div_pow,hb,mul_div_cancel_right]
    obtain ⟨z,hz⟩ := hp
    obtain ⟨d,hd⟩ : n ∣ N := by unfold N wangExponent; split <;> simp
    intro v _
    refine ⟨eval v (principalIdele₄ K (z * y ^ d)), ?_⟩
    rw [← map_pow,← map_pow,mul_pow,hz,← pow_mul,mul_comm d,← hd,← hy]

theorem wang_of_finite_classes
    {k : CharactersWithLocalConditions.Fld} [NumberField k] (e : k ≃+* K)
    (hf : ∀ S : Finset (Place k), ∀ N : ℕ, N ≠ 0 → FiniteClasses S N)
    (hd : ∀ S : Finset (Place k), ∀ n : ℕ, n ≠ 0 → DetectsPowers S n) :
    NumberFieldES.GoodReduction.GrunwaldWang K :=
  grunwald_wang K ⟨k,inferInstance,⟨e⟩,fun S n hn =>
    separate_powers hn (hf S _ (by unfold wangExponent; split <;> simp [hn])) (hd S n hn)⟩

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.separate_powers
#print axioms NumberFieldES.Wang.wang_of_finite_classes