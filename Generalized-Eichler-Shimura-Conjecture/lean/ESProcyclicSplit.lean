import Mathlib

/-!
# Extending invariant maps from a normal factor

Write each element uniquely as a point of the normal subgroup times a
point in the compact closure of positive powers.  The complement of the
kernel of the extension is a compact product image.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped Pointwise

namespace NumberFieldES

theorem procyclic_split {A I Γ : Type*}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A]
    [Group I] [TopologicalSpace I] [CompactSpace I] [Group Γ]
    (i : I →* A) (hi : Topology.IsClosedEmbedding i)
    (hn : i.range.Normal) (J : A)
    (prod : ∀ a : A, ∃ h : A, h ∈ closure (Set.range fun m : ℕ => J^m) ∧ a*h⁻¹ ∈ i.range)
    (disj : ∀ h : A, h ∈ closure (Set.range fun m : ℕ => J^m) → h ∈ i.range → h=1)
    (T : I →* Γ) (ho : IsOpen (T.ker : Set I))
    (conj : ∀ a : A, ∀ g g' : I, i g' = a * i g * a⁻¹ → T g' = T g) :
    ∃ r : A →* Γ, IsOpen (r.ker : Set A) ∧ ∀ g, r (i g) = T g := by
  let H := (Subgroup.zpowers J).topologicalClosure
  have ch : (H : Set A) = closure (Set.range fun m : ℕ => J^m) := by
    unfold H
    rw [Subgroup.topologicalClosure_coe, Subgroup.coe_zpowers,
      closure_range_zpow_eq_pow]
  rw [← ch] at prod disj
  have ex (a : A) : ∃ g : I, ∃ h : A, h ∈ H ∧ a = i g * h := by
    obtain ⟨h,hh,g,hg⟩ := prod a
    exact ⟨g,h,hh,by rw [hg, inv_mul_cancel_right]⟩
  choose s t ht hs using ex
  have factor (g : I) (h : A) (hh : h ∈ H) : s (i g * h) = g := by
    let a := i g * h
    have e : (i (s a))⁻¹ * i g = t a * h⁻¹ := by
      have h' : i g = (i (s a) * t a) * h⁻¹ := by rw [← hs a]; simp [a]
      rw [h', ← mul_assoc, inv_mul_cancel_left]
    have he : t a * h⁻¹ = 1 := disj _ (H.mul_mem (ht a) (H.inv_mem hh))
      (by rw [← e]; exact i.range.mul_mem (i.range.inv_mem ⟨_,rfl⟩) ⟨_,rfl⟩)
    exact hi.injective (inv_mul_eq_one.mp (e.trans he))
  have one : T (s 1) = 1 := by
    have h := factor 1 1 H.one_mem
    simpa using congrArg T h
  have mul (a b : A) : T (s (a*b)) = T (s a) * T (s b) := by
    obtain ⟨u,hu⟩ := hn.conj_mem (i (s b)) ⟨s b,rfl⟩ (t a)
    have h : a*b = i (s a*u) * (t a*t b) := by
      rw [map_mul,hu]
      calc
        a*b = (i (s a) * t a) * (i (s b) * t b) := congrArg₂ (· * ·) (hs a) (hs b)
        _ = _ := by group
    rw [h, factor _ _ (H.mul_mem (ht a) (ht b)), map_mul, conj _ _ _ hu]
  let r : A →* Γ := { toFun := fun a => T (s a), map_one' := one, map_mul' := mul }
  refine ⟨r,?_,fun g => ?_⟩
  · have comp : (r.ker : Set A)ᶜ = (i '' (T.ker : Set I)ᶜ) * (H : Set A) := by
      ext a
      constructor
      · intro ha
        exact ⟨_,⟨s a,ha,rfl⟩,_,ht a,(hs a).symm⟩
      · rintro ⟨_,⟨g,hg,rfl⟩,h,hh,rfl⟩
        change T (s (i g * h)) ≠ 1
        rw [factor g h hh]
        exact hg
    rw [← isClosed_compl_iff, comp]
    have hc : IsCompact (H : Set A) := by rw [ch]; exact isClosed_closure.isCompact
    exact ((ho.isClosed_compl.isCompact.image hi.continuous).mul hc).isClosed
  · change T (s (i g)) = T g
    simpa using congrArg T (factor g 1 H.one_mem)

end NumberFieldES
#print axioms NumberFieldES.procyclic_split

