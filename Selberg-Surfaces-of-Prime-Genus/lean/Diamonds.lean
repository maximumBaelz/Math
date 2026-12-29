import CuspTransfer
set_option autoImplicit false
noncomputable section
open Real Set Filter Topology
namespace Fill

open UpperHalfPlane Matrix
open scoped MatrixGroups Laplacian ContDiff
namespace Lift

def primeUnit {M : ℕ} (l : Good M) : (ZMod M)ˣ :=
  ZMod.unitOfCoprime l.val (l.property.1.coprime_iff_not_dvd.mpr l.property.2)

structure Space (M : ℕ) (μ : ℝ) where
  V : Type
  [grp : AddCommGroup V]
  [vec : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  form : V →ₗ[ℂ] Form
  cusp : ∀ v, v ≠ 0 → oneForm M (form v) μ
  complete : ∀ f, oneForm M f μ → ∃ v, ∀ z : ℍ, form v z = f z
  D : (ZMod M)ˣ →* Module.End ℂ V
  T : Good M → Module.End ℂ V
  comm : ∀ i j, Commute (T i) (T j)
  mixed : ∀ d l, Commute (D d) (T l)
  slash : ∀ g : SL(2, ℤ), (M:ℤ) ∣ g 1 0 → ∃ d : (ZMod M)ˣ,
    (d:ZMod M) = ((g 1 1 : ℤ):ZMod M) ∧
    ∀ v (z : ℍ), form v (g • z : ℍ) = form (D d v) z
  hecke : ∀ (l : Good M) v (z : ℍ), form (T l v) z =
    (Real.sqrt (l.val:ℝ) : ℂ)⁻¹ *
      (form (D (primeUnit l) v) ((l.val:ℂ)*z) +
         ∑ b ∈ Finset.range l.val, form v (((z:ℂ)+b)/l.val))

theorem select {M : ℕ} {μ : ℝ} (p : Space M μ) {f : Form} (hf : oneForm M f μ) :
    ∃ (χ : DirichletCharacter ℂ M) (u : Form), Cusp χ u μ ∧
      ∀ l : Good M, ∃ c : ℂ, ∀ z : ℍ, op χ l u z = c*u z := by
  let := p.grp
  let := p.vec
  let := p.finite
  obtain ⟨w,hw⟩ := p.complete f hf
  obtain ⟨z,hz⟩ := hf.1.2.1
  have hn : w ≠ 0 := by
    intro h
    apply hz
    rw [← hw z,h,map_zero]
    rfl
  let : Nontrivial p.V := ⟨⟨w,0,hn⟩⟩
  let A : (ZMod M)ˣ ⊕ Good M → Module.End ℂ p.V := Sum.elim p.D p.T
  have hA : ∀ i j, Commute (A i) (A j) := by
    rintro (i|i) (j|j)
    · change p.D i * p.D j = p.D j * p.D i
      rw [← map_mul,mul_comm, map_mul]
    · exact p.mixed i j
    · exact (p.mixed j i).symm
    · exact p.comm i j
  obtain ⟨v,hv,all⟩ := simultaneous A hA
  choose c hc using fun d => all (Sum.inl d)
  change ∀ d, p.D d v = c d • v at hc
  let η : (ZMod M)ˣ →* ℂ :=
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← hc,map_one,one_smul]
        rfl
      map_mul' := by
        intro x y
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← hc,map_mul,Module.End.mul_apply,hc,map_smul,hc,smul_smul,mul_comm] }
  let χ : DirichletCharacter ℂ M := MulChar.ofUnitHom η.toHomUnits
  have hχ (d : (ZMod M)ˣ) : χ (d:ZMod M) = c d := by
    exact MulChar.ofUnitHom_coe η.toHomUnits d
  obtain ⟨⟨hs,hv',he,hb,h0⟩,_⟩ := p.cusp v hv
  refine ⟨χ,p.form v,⟨hs,hv',he,?_,hb,h0⟩,?_⟩
  · intro g hg z
    obtain ⟨d,hd,eq⟩ := p.slash g hg
    rw [eq,← hd,hχ,hc,map_smul]
    rfl
  · intro l
    obtain ⟨a,ha⟩ := all (Sum.inr l)
    change p.T l v = a • v at ha
    refine ⟨a,fun z => ?_⟩
    have h := p.hecke l v z
    rw [ha,map_smul,hc,map_smul] at h
    have ee := hχ (primeUnit l)
    simp only [primeUnit,ZMod.coe_unitOfCoprime] at ee
    unfold op
    rw [ee]
    exact h.symm

theorem spectral {N : ℕ} {r : ℝ} (hn : 0 < N) (s : InputS)
    (exceptional : r < 1/4 → ∃ f, principalForm N f r)
    (p : Space (N^2) r) : 1/4 ≤ r := by
  by_contra! hr
  obtain ⟨f,hf⟩ := exceptional hr
  obtain ⟨χ,u,hu,ht⟩ := select p (rescale_cusp hn hf)
  obtain ⟨t,he⟩ := s _ χ u r (by positivity) hu ht
  linarith [sq_nonneg t]

end Lift
end Fill

