import ESLocalHecke

/-!
# The decomposition group form of the extension theorem over subfields of ℚbar

Pass from the local Weil groups to the full decomposition groups by density
in the Krull topology. The prescribed exponent is unchanged in this step.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace NumberFieldES.Wang
open NumberField Filter Topology WeilDeligneTheory CharactersWithLocalConditions
open NumberFieldES.GoodReduction (Place wangExponent)

theorem eq_on_decomposition (x : Pt) (f h : x.D →* ℂˣ)
    (hfo : IsOpen (f.ker : Set x.D)) (hho : IsOpen (h.ker : Set x.D))
    (hW : ∀ d : x.D, (d.val ∈ x.W) → f d = h d) (d : x.D) : f d = h d := by
  have hw : WeilDeligneTheory.T.Weil := Results.words.1.2.2.1.2.1
  have hU : ((f.ker : Set x.D) ∩ (h.ker : Set x.D)) ∈ 𝓝 (1 : x.D) :=
    (hfo.inter hho).mem_nhds ⟨f.ker.one_mem,h.ker.one_mem⟩
  rw [show 𝓝 (1 : x.D) = Filter.comap (Subtype.val : x.D → G) (𝓝 (1 : G)) from
    nhds_subtype (x.D : Set G) 1] at hU
  obtain ⟨A,hA,hsub⟩ := Filter.mem_comap.mp hU
  obtain ⟨N,hN,hfix⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb A).mp hA
  obtain ⟨w,hw',hd⟩ := hw.dense x N hN d.val d.property
  let b : x.D := ⟨w,(hw.le x).2 hw'⟩
  have h1 : b⁻¹ * d ∈ f.ker ∧ b⁻¹ * d ∈ h.ker :=
    hsub (show b⁻¹ * d ∈ Subtype.val ⁻¹' A from hfix hd)
  change f (b⁻¹ * d) = 1 ∧ h (b⁻¹ * d) = 1 at h1
  rw [map_mul,map_mul,map_inv,map_inv,inv_mul_eq_one,inv_mul_eq_one] at h1
  exact h1.1.symm.trans ((hW b hw').trans h1.2)

variable {k : Fld} [NumberField k]

def globalIncl (k : Fld) (P : Ideal Zb) : AutomorphyLiftingStatement.loc k P →* Gal k :=
  Subgroup.inclusion (show AutomorphyLiftingStatement.loc k P ≤ Gal k from inf_le_right)

theorem field_extension {S : Finset (Place k)} {n : ℕ} (hn : n ≠ 0)
    (sep : PowerSeparation S n) (P : Place k → Ideal Zb)
    (hm : ∀ v, (P v).IsMaximal) (hp : ∀ v, (P v).under (𝓞 k) = v.asIdeal)
    (χ : ∀ v, AutomorphyLiftingStatement.loc k (P v) →* ℂˣ)
    (hχ : ∀ v ∈ S, IsOpen ((χ v).ker : Set (AutomorphyLiftingStatement.loc k (P v))) ∧
      ∀ g, χ v g ^ n = 1) :
    ∃ ψ : Gal k →* ℂˣ, IsOpen (ψ.ker : Set (Gal k)) ∧
      (∀ g, ψ g ^ wangExponent n = 1) ∧ ∀ v ∈ S, ∀ g, ψ (globalIncl k (P v) g) = χ v g := by
  classical
  let x (v : Place k) : Pt := ⟨k,inferInstance,v,P v,hm v,hp v⟩
  have choices (v : Place k) :
      ∃ θ : (v.adicCompletion k)ˣ →* ℂˣ, v ∈ S →
        IsOpen (θ.ker : Set (v.adicCompletion k)ˣ) ∧ (∀ a, θ a ^ n = 1) ∧
        ∀ (w : (x v).W) (g : (x v).D), (g : G) = w → θ (weilReciprocityMap (x v) w) = χ v g := by
    by_cases h : v ∈ S
    · obtain ⟨θ,hθ⟩ := rec_character (x v) hn (χ v) (hχ v h).1 (hχ v h).2
      exact ⟨θ,fun _ => hθ⟩
    · exact ⟨1,fun e => (h e).elim⟩
  choose θ hθ using choices
  obtain ⟨ψ,ho,he,hψ⟩ := galois_extension hn sep θ
    (fun v hv => ⟨(hθ v hv).1,(hθ v hv).2.1⟩)
  refine ⟨ψ,ho,he,?_⟩
  intro v hv
  have hc : Continuous (globalIncl k (P v)) :=
    continuous_subtype_val.subtype_mk (fun g => g.property.2)
  apply eq_on_decomposition (x v) (ψ.comp (globalIncl k (P v))) (χ v)
    (ho.preimage hc) (hχ v hv).1
  intro d hd
  let w : (x v).W := ⟨d.val,hd⟩
  obtain ⟨a,ha⟩ := local_idele v (weilReciprocityMap (x v) w)
  exact (hψ v hv (P v) (hm v) (hp v) w (globalIncl k (P v) d) a rfl ha).trans
    ((hθ v hv).2.2 w d rfl)

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.eq_on_decomposition
#print axioms NumberFieldES.Wang.field_extension