import LocalHecke

/-! A single trivial-character eigenform clause at the discriminant suffices
for the weak spectral bound. We restrict the good-prime Hecke operators to
the simultaneous fixed space of the diamonds before selecting a vector. -/
set_option autoImplicit false
noncomputable section

namespace Selberg
namespace NewTrace

open UpperHalfPlane
variable {M : ℕ} {μ : ℝ} {f : TestFn}

/-- Preserve the trivial character when selecting a simultaneous eigenfunction. -/
theorem select_trivial (p : Fill.Lift.Space M μ) (hf : Cusp M f μ) :
    ∃ u, Cusp M u μ ∧ Good M u := by
  let := p.grp
  let := p.vec
  let := p.finite
  obtain ⟨w,hw⟩ := p.complete f (one_form hf)
  have hw0 : w ≠ 0 := by
    obtain ⟨z,hz⟩ := hf.1.2.1
    intro h
    apply hz
    rw [← hw z,h,map_zero]
    rfl
  have hfixed (d : (ZMod M)ˣ) : p.D d w = w := by
    obtain ⟨g,hg⟩ := Fill.Lift.Slash.exists_rep d
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hg.c
    obtain ⟨e,he,eq⟩ := p.slash g hc
    have he' : e = d := Units.ext (he.trans hg.dval)
    subst e
    by_contra h
    obtain ⟨z,hz⟩ := (p.cusp _ (sub_ne_zero.mpr h)).1.2.1
    apply hz
    rw [map_sub, Pi.sub_apply, ← eq w z, hw, hw, hf.2.1 g hc, sub_self]
  let W : Submodule ℂ p.V :=
    { carrier := {v | ∀ d, p.D d v = v}
      zero_mem' := fun _ => map_zero _
      add_mem' := fun ha hb d => by rw [map_add, ha d, hb d]
      smul_mem' := fun c _ ha d => by rw [map_smul, ha d] }
  have hwW : w ∈ W := hfixed
  let : Nontrivial W := ⟨⟨⟨w,hwW⟩,0,fun h => hw0 (congrArg Subtype.val h)⟩⟩
  have stable (l : Fill.Good M) : ∀ v ∈ W, p.T l v ∈ W := by
    intro v hv d
    change (p.D d * p.T l) v = p.T l v
    rw [(p.mixed d l).eq, Module.End.mul_apply, hv d]
  let T (l : Fill.Good M) : Module.End ℂ W := (p.T l).restrict (stable l)
  have comm (i j : Fill.Good M) : Commute (T i) (T j) := by
    change T i * T j = T j * T i
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (p.T i * p.T j) v.val = (p.T j * p.T i) v.val
    rw [(p.comm i j).eq]
  obtain ⟨v,hv,he⟩ := Fill.simultaneous T comm
  have hv0 : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have hvD : ∀ d, p.D d v.val = v.val := v.property
  obtain ⟨⟨hs,hne,heig,hbd,hcus⟩,_⟩ := p.cusp _ hv0
  refine ⟨p.form v.val,⟨⟨hs,hne,heig⟩,?_,hbd,hcus⟩,?_⟩
  · intro g hg z
    obtain ⟨d,_,eq⟩ := p.slash g hg
    rw [eq, hvD d]
  · intro l hl hd
    let q : Fill.Good M := ⟨l,hl,hd⟩
    obtain ⟨a,ha⟩ := he q
    have hval : p.T q v.val = a • v.val := congrArg Subtype.val ha
    refine ⟨a,fun z => ?_⟩
    have h := p.hecke q v.val z
    rw [hval, map_smul, Pi.smul_apply, smul_eq_mul, hvD] at h
    rw [ite_eq_right hd]
    exact h.symm

/-- The only eigenform input is the trivial character at the original level. -/
theorem weak_trivial (hM : 0 < M)
    (s : Interface.EigenformsClause (1 : DirichletCharacter ℂ M))
    (hf : Cusp M f μ) : 1/4 ≤ μ := by
  obtain ⟨p⟩ := Fill.Lift.Slash.space_nonempty hM μ
  obtain ⟨u,hu,hg⟩ := select_trivial p hf
  have hall : ∀ l : Fill.Good M, ∃ c : ℂ, ∀ z : ℍ,
      Fill.op (1 : DirichletCharacter ℂ M) l u z = c * u z := by
    intro l
    obtain ⟨c,hc⟩ := hg l.val l.property.1 l.property.2
    refine ⟨c,fun z => ?_⟩
    rw [← Interface.good_prime, (Interface.prime_equation l.property.1).mp hc]
    rfl
  obtain ⟨t,ht⟩ := Interface.spectral s (Interface.trivial_cusp hu) hall
  linarith [sq_nonneg t]

theorem all_positive_trivial {q r : ℕ} {Γ : Lattice}
    (s : Interface.EigenformsClause (1 : DirichletCharacter ℂ (q*r)))
    (jl : Correspondence) (hΓ : orderFamily q r Γ) (hm : μ ∈ PosSpectrum Γ) :
    1/4 ≤ μ := by
  rw [jl q r Γ hΓ] at hm
  obtain ⟨_,v,hv,_⟩ := hm
  exact weak_trivial (Nat.mul_pos hΓ.1.pos hΓ.2.1.pos) s hv

/-- The endpoint exclusion also needs only the trivial character at this level. -/
theorem strict_trivial {q r : ℕ} {Γ : Lattice}
    (s : Interface.EigenformsClause (1 : DirichletCharacter ℂ (q*r)))
    (u : Interface.Eigenvalues (1 : DirichletCharacter ℂ (q*r)))
    (jl : Correspondence) (hΓ : orderFamily q r Γ) (hm : μ ∈ PosSpectrum Γ) :
    1/4 < μ := by
  apply (all_positive_trivial s jl hΓ hm).lt_of_ne
  intro he
  rw [← he, jl q r Γ hΓ] at hm
  obtain ⟨_,v,hv,hn,_⟩ := hm
  obtain ⟨w,c,hw,hwc,hs⟩ := at_bad_prime hΓ.1 hv hn
  exact bad_prime_non_torsion hΓ.1 hs
    (Interface.endpoint u (Interface.trivial_cusp hw) hΓ.1 (dvd_mul_right q r)
      ((Interface.prime_equation hΓ.1).mp hwc))

end NewTrace

variable (ex : OrderExistence orderFamily) (vol : CovolumeFormula)
    (gb : GaussBonnet) (sp : CompactSpectrum) (jl : NewTrace.Correspondence)
include ex vol gb sp jl

/-- A fixed prime genus different from 13 only needs the level 13p clause. -/
theorem prime_trivial {p : ℕ} (hp : p.Prime) (hne : 13 ≠ p)
    (s : Interface.EigenformsClause (1 : DirichletCharacter ℂ (13*p))) :
    HasGap p (fun μ => 1/4 ≤ μ) := by
  have cov := factor_volume vol
  have h13 : Nat.Prime 13 := by decide
  obtain ⟨Γ,hΓ,hd,hc⟩ := order_construction ex cov 13 p h13 hp hne
  have cl := closed_of_trace order_trace h13 (.inl rfl) hΓ hd hc
  have gen := genus_of_pair cov gb hp h13 hp hne rfl hΓ cl
  obtain ⟨μ,hμ⟩ := first_of_discrete sp Γ cl
  exact ⟨Γ,μ,cl,gen,hμ,NewTrace.all_positive_trivial s jl hΓ hμ.1⟩

/-- Infinitely many suitable levels 13p give unbounded prime genera. -/
theorem unbounded_trivial
    (hi : {p : ℕ | p.Prime ∧
      Interface.EigenformsClause (1 : DirichletCharacter ℂ (13*p))}.Infinite)
    (B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ HasGap p (fun μ => 1/4 ≤ μ) := by
  obtain ⟨p,⟨hp,s⟩,hlt⟩ := hi.exists_gt (max B 13)
  obtain ⟨hB,h13⟩ := max_lt_iff.mp hlt
  exact ⟨p,hB,hp,prime_trivial ex vol gb sp jl hp h13.ne s⟩

end Selberg
