import ESWangBasic
import ESLocalDvd

/-!
# Finite representatives modulo powers from units and ideal classes

The group argument uses representatives twice. First fix the valuations
modulo N at the exceptional places. A ratio with the chosen representative
has an N-th root as an ideal. Taking the class of that root leaves a finite
second choice. Ratios inside each resulting class are products of units
and N-th powers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace NumberFieldES.Wang

open Function

theorem finite_representatives
    {G H U ι : Type} [CommGroup G] [CommGroup H] [CommGroup U] [Finite ι]
    (p : G →* H) (j : U →* G) (N : ℕ)
    (hk : p.ker ≤ j.range)
    (hc : Finite (H ⧸ p.range))
    (hu : Finite (U ⧸ (powMonoidHom N : U →* U).range))
    (A : Set G) (c : A → ι)
    (hr : ∀ x y : A, c x = c y → ∃ J : H, J ^ N = p (x.val / y.val)) :
    ∃ T : Finset G, ∀ g ∈ A, ∃ t ∈ T, ∃ y : G, g = t * y ^ N := by
  classical
  by_cases hA : Nonempty A
  · have hroot (x : A) : ∃ J : H, J ^ N = p (x.val / (invFun c (c x)).val) :=
      hr x _ (invFun_eq ⟨x,rfl⟩).symm
    choose J hJ using hroot
    let C := ι × (H ⧸ p.range)
    let D := U ⧸ (powMonoidHom N : U →* U).range
    let f : A → C := fun x => (c x, QuotientGroup.mk (J x))
    let t : C × D → G := fun z => (invFun f z.1).val * j z.2.out
    refine ⟨(Set.finite_range t).toFinset, ?_⟩
    intro g hg
    let x : A := ⟨g,hg⟩
    let a := invFun f (f x)
    have hf : f x = f a := (invFun_eq ⟨x,rfl⟩).symm
    have hca : c x = c a := congrArg Prod.fst hf
    have hd : J x / J a ∈ p.range :=
      QuotientGroup.eq_iff_div_mem.mp (congrArg Prod.snd hf)
    obtain ⟨y,hy⟩ := hd
    have he : p (y ^ N) = p (x.val / a.val) := by
      rw [map_pow,hy,div_pow,hJ,hJ,hca,← map_div]
      rw [div_div_div_cancel_right]
    have hker : x.val / a.val / y ^ N ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_div,he,div_self']
    obtain ⟨u,hju⟩ := hk hker
    let d : D := QuotientGroup.mk u
    have hm : u / d.out ∈ (powMonoidHom N : U →* U).range :=
      QuotientGroup.eq_iff_div_mem.mp (Quotient.out_eq d).symm
    obtain ⟨b,hb⟩ := hm
    change b ^ N = u / d.out at hb
    have hbu : u = d.out * b ^ N := by rw [hb,mul_div_cancel]
    refine ⟨t (f x,d),Set.Finite.mem_toFinset _ |>.mpr ⟨(f x,d),rfl⟩,j b * y,?_⟩
    change x.val = a.val * j d.out * (j b * y) ^ N
    calc
      x.val = a.val * (x.val / a.val / y ^ N) * y ^ N := by rw [mul_assoc,div_mul_cancel,mul_div_cancel]
      _ = a.val * j (d.out * b ^ N) * y ^ N := by rw [← hbu,hju]
      _ = _ := by rw [map_mul,map_pow,mul_pow]; ac_rfl
  · exact ⟨∅, fun x hx => (hA ⟨⟨x,hx⟩⟩).elim⟩

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

theorem principal_kernel_units :
    (toPrincipalIdeal (𝓞 K) K).ker ≤
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range := by
  intro x hx
  have he : toPrincipalIdeal (𝓞 K) K 1 = toPrincipalIdeal (𝓞 K) K x :=
    (map_one _).trans (show toPrincipalIdeal (𝓞 K) K x = 1 from hx).symm
  have hi := congrArg Units.val he
  rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, Units.val_one] at hi
  obtain ⟨u,hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hi
  refine ⟨u, Units.ext ?_⟩
  change algebraMap (𝓞 K) K u.val = x.val
  simpa only [Units.smul_def, Algebra.smul_def, mul_one] using hu

theorem principal_div_count (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    FractionalIdeal.count K v (toPrincipalIdeal (𝓞 K) K (x / y)).val =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) -
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (y : K)) := by
  let p := toPrincipalIdeal (𝓞 K) K
  rw [div_eq_mul_inv, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    FractionalIdeal.count_mul K v (p x).ne_zero (inv_ne_zero (p y).ne_zero),
    FractionalIdeal.count_inv, coe_toPrincipalIdeal, coe_toPrincipalIdeal, sub_eq_add_neg]

theorem principal_representatives
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N : ℕ) (hN : N ≠ 0)
    (hu : Finite ((𝓞 K)ˣ ⧸ (powMonoidHom N : (𝓞 K)ˣ →* (𝓞 K)ˣ).range))
    (hr : ∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      (∀ v : HeightOneSpectrum (𝓞 K), (N : ℤ) ∣ FractionalIdeal.count K v I.val) →
      ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, J ^ N = I) :
    ∃ T : Finset Kˣ, ∀ u : Kˣ, (∀ v ∉ S, (N : ℤ) ∣
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (u : K))) →
      ∃ t ∈ T, ∃ y : Kˣ, u = t * y ^ N := by
  classical
  let _ : NeZero N := ⟨hN⟩
  let f (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :=
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
  let A : Set Kˣ := {u | ∀ v ∉ S, (N : ℤ) ∣ f u v}
  let c (x : A) (v : S) : ZMod N := f x.val v.val
  have hc : Finite ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range) :=
    Finite.of_equiv (ClassGroup (𝓞 K)) (ClassGroup.equiv K).toEquiv
  apply finite_representatives _ _ N (principal_kernel_units K) hc hu A c
  intro x y hxy
  apply hr
  intro v
  rw [principal_div_count]
  by_cases h : v ∈ S
  · exact (ZMod.intCast_eq_intCast_iff_dvd_sub (f y.val v) (f x.val v) N).mp
      (congrFun hxy.symm ⟨v,h⟩)
  · exact dvd_sub (x.property v h) (y.property v h)

open NumberFieldES.GoodReduction (Place GrunwaldWang)

variable {K}

/-- Finiteness of Kˣ modulo N-th powers with the prescribed conditions away from S. -/
theorem finite_classes (S : Finset (Place K)) (N : ℕ) (hN : N ≠ 0) : FiniteClasses S N := by
  obtain ⟨T,hT⟩ := principal_representatives K S N hN
    (finite_units K N hN) (fractional_root K N hN)
  exact ⟨T, fun u hu => hT u (local_dvd_outside hu)⟩

theorem wang_of_detection {k : CharactersWithLocalConditions.Fld} [NumberField k] (e : k ≃+* K)
    (hd : ∀ S : Finset (Place k), ∀ n : ℕ, n ≠ 0 → DetectsPowers S n) :
    GrunwaldWang K :=
  wang_of_finite_classes e finite_classes hd

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.finite_representatives
#print axioms NumberFieldES.Wang.principal_kernel_units
#print axioms NumberFieldES.Wang.principal_div_count
#print axioms NumberFieldES.Wang.principal_representatives
#print axioms NumberFieldES.Wang.finite_classes
#print axioms NumberFieldES.Wang.wang_of_detection