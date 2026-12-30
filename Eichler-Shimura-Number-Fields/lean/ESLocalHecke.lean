import ESIdeleHecke

/-!
# Finite characters at a nonarchimedean place

The strict inverse function theorem at 1 gives openness of the kernel for
any character killed by n, including when the residual characteristic divides n.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace NumberFieldES.Wang
open NumberField Filter Topology WeilDeligneTheory CharactersWithLocalConditions
open NumberFieldES.GoodReduction (Place wangExponent)

theorem power_neighbourhood {F : Type} [NormedField F] [CompleteSpace F] [CharZero F]
    {n : ℕ} (hn : n ≠ 0) : Set.range (fun x : F => x ^ n) ∈ 𝓝 (1 : F) := by
  by_cases h : ∃ x : F, x ≠ 0 ∧ ‖x‖ ≠ 1
  · let _ := NontriviallyNormedField.ofNormNeOne h
    have d : HasStrictDerivAt (fun x : F => x ^ n) (n : F) 1 := by
      simpa using hasStrictDerivAt_pow n (1 : F)
    have hm := d.map_nhds_eq (Nat.cast_ne_zero.mpr hn)
    rw [one_pow] at hm
    rw [← hm]
    exact Filter.range_mem_map
  · push Not at h
    filter_upwards [Metric.ball_mem_nhds (1 : F) (show (0 : ℝ) < 1 by norm_num)] with x hx
    have h1 : x = 1 := by
      by_contra hne
      have ht : ‖x - 1‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hx
      exact ht.ne (h _ (sub_ne_zero.mpr hne))
    exact ⟨1, (one_pow _).trans h1.symm⟩

theorem local_open {F : Type} [NormedField F] [CompleteSpace F] [CharZero F]
    {n : ℕ} (hn : n ≠ 0) (χ : Fˣ →* ℂˣ) (h : ∀ x, χ x ^ n = 1) :
    IsOpen (χ.ker : Set Fˣ) := by
  apply χ.ker.isOpen_of_mem_nhds (g := 1)
  have hm : Units.val ⁻¹' Set.range (fun x : F => x ^ n) ∈ 𝓝 (1 : Fˣ) :=
    Units.continuous_val.continuousAt (power_neighbourhood hn)
  filter_upwards [hm] with x hx
  obtain ⟨b,hb⟩ := hx
  change b ^ n = x.val at hb
  have hne : b ≠ 0 := by
    intro he
    rw [he,zero_pow hn] at hb
    exact x.ne_zero hb.symm
  have he : x = Units.mk0 b hne ^ n := Units.ext (hb.symm.trans (Units.val_pow_eq_pow_val (Units.mk0 b hne) n).symm)
  change χ x = 1
  rw [he,map_pow,h]

theorem local_idele {K : Type} [Field K] [NumberField K] (v : Place K) (b : (v.adicCompletion K)ˣ) :
    ∃ a : IdeleGroup₄ K, IsLocalIdeleAtFinitePlace v b a := by
  classical
  let U := fun w : Place K => w.adicCompletionIntegers K
  let f : v.adicCompletion K →* IsDedekindDomain.FiniteAdeleRing (𝓞 K) K :=
    { toFun := RestrictedProduct.mulSingle U v
      map_one' := RestrictedProduct.mulSingle_one U v
      map_mul' := RestrictedProduct.mulSingle_mul U v }
  exact ⟨(1, Units.map f b), rfl, RestrictedProduct.mulSingle_eq_same U v b.val,
    fun _ h => RestrictedProduct.mulSingle_eq_of_ne U b.val h⟩

theorem rec_character (x : Pt) {n : ℕ} (hn : n ≠ 0) (χ : x.D →* ℂˣ)
    (ho : IsOpen (χ.ker : Set x.D)) (he : ∀ g, χ g ^ n = 1) :
    ∃ θ : x.Kˣ →* ℂˣ, IsOpen (θ.ker : Set x.Kˣ) ∧ (∀ a, θ a ^ n = 1) ∧
      ∀ (w : x.W) (g : x.D), (g : G) = w → θ (weilReciprocityMap x w) = χ g := by
  have hr : WeilDeligneTheory.T.Rec := Results.words.1.2.2.1.2.2.2.2.2.1
  have hw : WeilDeligneTheory.T.Weil := Results.words.1.2.2.1.2.1
  have hk : (commutator x.D).topologicalClosure ≤ χ.ker :=
    (commutator x.D).topologicalClosure_minimal (Abelianization.commutator_subset_ker χ)
      (OpenSubgroup.isClosed ⟨χ.ker, ho⟩)
  let f := QuotientGroup.lift _ χ hk
  let θ := (f.comp (localArtinMap₂ x))⁻¹
  have ht (w : x.W) (g : x.D) (hg : (g : G) = w) : θ (weilReciprocityMap x w) = χ g := by
    change (f (localArtinMap₂ x (weilReciprocityMap x w)))⁻¹ = χ g
    rw [hr.spec x w g hg,map_inv,inv_inv]
    rfl
  have hnθ (a : x.Kˣ) : θ a ^ n = 1 := by
    obtain ⟨w,rfl⟩ := hr.surj x a
    rw [ht w ⟨w.val,(hw.le x).2 w.property⟩ rfl]
    exact he _
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
  exact ⟨θ,local_open hn θ hnθ,hnθ,ht⟩

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.power_neighbourhood
#print axioms NumberFieldES.Wang.local_open
#print axioms NumberFieldES.Wang.local_idele
#print axioms NumberFieldES.Wang.rec_character