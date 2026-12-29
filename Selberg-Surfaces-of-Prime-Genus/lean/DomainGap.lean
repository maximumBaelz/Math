import DomainEnergy
import Area

/-! Choice of fundamental domain has no effect on either variational gap. -/
set_option autoImplicit false
noncomputable section
namespace Fill.Surface

open Set UpperHalfPlane MeasureTheory CongruenceSubgroup Q

variable {N : ℕ} {s t : Set ℍ}

private theorem move_quotients
    (hs : IsFundamentalDomain (Gamma N) s volume)
    (ht : IsFundamentalDomain (Gamma N) t volume)
    {d : Area (volume.restrict s)} {e : Area (volume.restrict t)}
    (he : d.w = e.w) (hw : ∀ g : Gamma N, ∀ z, d.w (g • z) = d.w z)
    {P : Set (ℍ → ℝ)} (hp : P ⊆ tests N) :
    quotients d coords P ⊆ quotients e coords P := by
  rintro _ ⟨u,hu,rfl⟩
  have h := hp hu.mem
  have hi (g : Gamma N) (z : ℍ) : u (g • z) = u z := h.2 g.val g.property z
  have hg (g : Gamma N) (z : ℍ) : grad coords u (g • z) = grad coords u z :=
    grad_invariant h g.val g.property z
  have h1 (g : Gamma N) (z : ℍ) : d.w (g • z) * u (g • z) = d.w z * u z := by
    rw [hw,hi]
  have h2 (g : Gamma N) (z : ℍ) : d.w (g • z) * u (g • z)^2 = d.w z * u z^2 := by
    rw [hw,hi]
  have hm : mass2 d u = mass2 e u := by
    rw [mass2,mass2,← he]
    exact hs.setIntegral_eq ht (f := fun z => d.w z * u z^2) h2
  have ha : energy coords d u = energy coords e u := by
    rw [conformal,conformal]
    exact hs.setIntegral_eq ht hg
  refine ⟨u,⟨hu.mem,hu.regX,hu.regY,(hs.integrableOn_iff ht hg).mp hu.dir,?_,?_,?_,
    hu.norm.trans_eq hm⟩,by rw [ha,hm]⟩
  · rw [← he]
    exact (hs.integrableOn_iff ht (f := fun z => d.w z * u z) h1).mp hu.integrable
  · rw [← he]
    exact (hs.integrableOn_iff ht (f := fun z => d.w z * u z^2) h2).mp hu.square
  · rw [← he,← hs.setIntegral_eq ht (f := fun z => d.w z * u z) h1]
    exact hu.zero

theorem gap_independent
    (hs : IsFundamentalDomain (Gamma N) s volume)
    (ht : IsFundamentalDomain (Gamma N) t volume)
    {d : Area (volume.restrict s)} {e : Area (volume.restrict t)}
    (he : d.w = e.w) (hw : ∀ g : Gamma N, ∀ z, d.w (g • z) = d.w z)
    {P : Set (ℍ → ℝ)} (hp : P ⊆ tests N) :
    gap d coords P = gap e coords P := by
  have hw' : ∀ g : Gamma N, ∀ z, e.w (g • z) = e.w z := he ▸ hw
  exact congrArg sInf (Subset.antisymm (move_quotients hs ht he hw hp)
    (move_quotients ht hs he.symm hw' hp))

/-- Both infima are intrinsic to the quotient for the given smooth test classes. -/
theorem gaps_on_domain [NeZero N] (hs : IsFundamentalDomain (Gamma N) s volume)
    [IsFiniteMeasure (volume.restrict s)] [NeZero (volume.restrict s)]
    {F : X → ℝ} (hn : 7 ≤ N) (h : Uniformized N F) :
    cuspGap (area N) N = cuspGap (volume.restrict s) N ∧
    filledGap (area N) hn h = filledGap (volume.restrict s) hn h := by
  have hr := region_fundamental (N := N) (by omega)
  constructor
  · exact gap_independent hr hs (d := cuspArea (area N)) (e := cuspArea (volume.restrict s))
      ((rfl : (cuspArea (area N)).w = (fun _ => (1:ℝ))).trans
        (rfl : (fun _ => (1:ℝ)) = (cuspArea (volume.restrict s)).w))
      (fun _ _ => rfl) (Subset.refl _)
  · refine gap_independent hr hs (d := filledArea (area N) hn h)
      (e := filledArea (volume.restrict s) hn h)
      ((rfl : (filledArea (area N) hn h).w = ratio F).trans
        (rfl : ratio F = (filledArea (volume.restrict s) hn h).w)) ?_ (fun _ hu => hu.1)
    intro g z
    change ratio F (g.val • z) = ratio F z
    rw [ratio,ratio,pr_smul]

end Fill.Surface
