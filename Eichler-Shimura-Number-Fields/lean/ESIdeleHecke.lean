import ESIdelePower

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace NumberFieldES.Wang
open NumberField Filter Topology WeilDeligneTheory CharactersWithLocalConditions
open NumberFieldES.GoodReduction (Place wangExponent)
variable {k : Fld} [NumberField k]

theorem hecke_lift {N : ℕ} (hN : N ≠ 0) (μ : IdeleGroup₄ k →* ℂˣ)
    (hμ : IsOpen (μ.ker : Set (IdeleGroup₄ k))) (hp : ∀ u, μ (principalIdele₄ k u) = 1)
    (he : ∀ x, μ x ^ N = 1) :
    ∃ ψ : Gal k →* rootsOfUnity N ℂ, IsOpen (ψ.ker : Set (Gal k)) ∧
      ∀ v P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
        IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) a →
        μ a = (ψ g : ℂˣ) := by
  have hh : WeilDeligneTheory.T.Hecke := Results.words.1.2.2.1.2.2.2.2.2.2.1
  let _ : NeZero N := ⟨hN⟩
  let f := μ.codRestrict (rootsOfUnity N ℂ) (fun x => (mem_rootsOfUnity ..).mpr (he x))
  have hf : f.ker = μ.ker := by
    ext x
    change f x = 1 ↔ μ x = 1
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  obtain ⟨ψ,L,hL,ht,hψ⟩ := hh.surj k _ f (hf.symm ▸ hμ) inferInstance (fun u => Subtype.ext (hp u))
  have ho : IsOpen (ψ.ker : Set (Gal k)) := by
    apply ψ.ker.isOpen_of_mem_nhds (g := 1)
    have h : IsOpen {g : Gal k | (g : G) ∈ Gal L} :=
      L.fixingSubgroup_isOpen.preimage continuous_subtype_val
    exact Filter.mem_of_superset (h.mem_nhds (Gal L).one_mem) (fun g hg => ht g hg)
  have hc : Continuous ψ := by
    apply continuous_of_continuousAt_one
    apply (continuousAt_const (y := (1 : rootsOfUnity N ℂ))).congr
    filter_upwards [ho.mem_nhds ψ.ker.one_mem] with g hg
    exact (show ψ g = 1 from hg).symm
  refine ⟨ψ,ho,?_⟩
  intro v P hP hq w g a hg ha
  have h := (hh.spec k _ ψ hc).2.2.2 v P hP hq w g a hg ha
  rw [hψ] at h
  exact congrArg Subtype.val h

theorem galois_extension {S : Finset (Place k)} {n : ℕ} (hn : n ≠ 0)
    (sep : PowerSeparation S n)
    (χ : ∀ v : Place k, (v.adicCompletion k)ˣ →* ℂˣ)
    (hχ : ∀ v ∈ S, IsOpen ((χ v).ker : Set (v.adicCompletion k)ˣ) ∧ ∀ b, χ v b ^ n = 1) :
    ∃ ψ : Gal k →* ℂˣ, IsOpen (ψ.ker : Set (Gal k)) ∧
      (∀ g, ψ g ^ wangExponent n = 1) ∧
      ∀ v ∈ S, ∀ P hP ho (w : WW k P) (g : Gal k) a, (g : G) = w →
        IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) a →
        ψ g = χ v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) := by
  obtain ⟨μ,hμ,hp,he,hv⟩ := idele_extension sep χ hχ
  have hN : wangExponent n ≠ 0 := by
    unfold wangExponent
    split <;> simp [hn]
  obtain ⟨ψ,hψ,hw⟩ := hecke_lift hN μ hμ hp he
  let f := (rootsOfUnity (wangExponent n) ℂ).subtype.comp ψ
  have hf : f.ker = ψ.ker := by
    ext g
    change (ψ g : ℂˣ) = 1 ↔ ψ g = 1
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨f, hf.symm ▸ hψ, fun g => (mem_rootsOfUnity ..).mp (ψ g).property, ?_⟩
  intro v hs P hP ho w g a hg ha
  exact (hw v P hP ho w g a hg ha).symm.trans (hv v hs _ a ha)

end NumberFieldES.Wang

#print axioms NumberFieldES.Wang.hecke_lift
#print axioms NumberFieldES.Wang.galois_extension