import ESPowerExtension
import ESCyclic
import Challenge

/-!
# Character extension on the idèles

The input is an arithmetic separation statement for principal idèles
modulo powers. It makes no reference to characters or Galois extensions.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace NumberFieldES.Wang
open NumberField IsDedekindDomain Filter Topology
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄ IsLocalIdeleAtFinitePlace)
open NumberFieldES.GoodReduction (Place wangExponent)
variable {K : Type} [Field K] [NumberField K]

def eval (v : Place K) : IdeleGroup₄ K →* (v.adicCompletion K)ˣ :=
  let φ : FiniteAdeleRing (𝓞 K) K →* v.adicCompletion K :=
    { toFun := fun x => x v, map_one' := rfl, map_mul' := fun _ _ => rfl }
  (Units.map φ).comp (MonoidHom.snd _ _)

theorem eval_continuous (v : Place K) : Continuous (eval v) := by
  have h : Continuous (fun x : FiniteAdeleRing (𝓞 K) K => x v) :=
    RestrictedProduct.continuous_eval v
  exact Units.continuous_iff.mpr
    ⟨h.comp (Units.continuous_val.comp continuous_snd),
     h.comp (Units.continuous_coe_inv.comp continuous_snd)⟩

def PowerSeparation (S : Finset (Place K)) (n : ℕ) : Prop :=
  ∃ U : OpenSubgroup (IdeleGroup₄ K),
    (∀ v ∈ S, ∀ b a, IsLocalIdeleAtFinitePlace v b a → a ∈ U) ∧
    ∀ u : Kˣ, ∀ x : IdeleGroup₄ K, principalIdele₄ K u * x ^ wangExponent n ∈ U →
      ∀ v ∈ S, ∃ b : (v.adicCompletion K)ˣ, eval v (principalIdele₄ K u) = b ^ n

theorem idele_extension {S : Finset (Place K)} {n : ℕ}
    (sep : PowerSeparation S n)
    (χ : ∀ v : Place K, (v.adicCompletion K)ˣ →* ℂˣ)
    (hχ : ∀ v ∈ S, IsOpen ((χ v).ker : Set (v.adicCompletion K)ˣ) ∧ ∀ b, χ v b ^ n = 1) :
    ∃ μ : IdeleGroup₄ K →* ℂˣ, IsOpen (μ.ker : Set (IdeleGroup₄ K)) ∧
      (∀ u, μ (principalIdele₄ K u) = 1) ∧ (∀ x, μ x ^ wangExponent n = 1) ∧
      ∀ v ∈ S, ∀ b a, IsLocalIdeleAtFinitePlace v b a → μ a = χ v b := by
  classical
  obtain ⟨U,hU,hp⟩ := sep
  let θ : IdeleGroup₄ K →* ℂˣ := ∏ v ∈ S, (χ v).comp (eval v)
  have hθ (x : IdeleGroup₄ K) : θ x = ∏ v ∈ S, χ v (eval v x) :=
    MonoidHom.finsetProd_apply (fun v => (χ v).comp (eval v)) S x
  have ht : IsOpen (θ.ker : Set (IdeleGroup₄ K)) := by
    apply θ.ker.isOpen_of_mem_nhds (g := 1)
    have he : ∀ᶠ x : IdeleGroup₄ K in 𝓝 1, ∀ v ∈ S, χ v (eval v x) = 1 := by
      apply (eventually_all_finset S).mpr
      intro v hv
      exact ((hχ v hv).1.preimage (eval_continuous v)).mem_nhds (by
        change χ v (eval v 1) = 1
        rw [map_one,map_one])
    filter_upwards [he] with x hx
    exact (hθ x).trans (Finset.prod_eq_one hx)
  have hh (a : Kˣ) (x : IdeleGroup₄ K)
      (hx : principalIdele₄ K a * x ^ wangExponent n ∈ U) :
      θ (principalIdele₄ K a * x ^ wangExponent n) = 1 := by
    rw [hθ]
    apply Finset.prod_eq_one
    intro v hv
    obtain ⟨b,hb⟩ := hp a x hx v hv
    obtain ⟨d,hd⟩ : n ∣ wangExponent n := by unfold wangExponent; split <;> simp
    rw [map_mul, hb, map_pow, map_mul, map_pow, map_pow, hd, pow_mul,
        (hχ v hv).2, (hχ v hv).2, one_pow, one_mul]
  obtain ⟨μ,hμ,hP,he,hres⟩ := extend_exponent (principalIdele₄ K) U θ ht (wangExponent n) hh
  refine ⟨μ,hμ,hP,he,?_⟩
  intro v hv b a ha
  rw [hres _ (hU v hv b a ha), hθ, Finset.prod_eq_single_of_mem v hv]
  · exact congrArg (χ v) (Units.ext ha.2.1)
  · intro w _ hw
    rw [show eval w a = 1 from Units.ext (ha.2.2 w hw), map_one]

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.eval_continuous
#print axioms NumberFieldES.Wang.idele_extension