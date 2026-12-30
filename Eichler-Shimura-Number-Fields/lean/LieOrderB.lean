import LieActionB
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open Module
open scoped Classical
namespace NumberFieldES.Lie

variable {K : Type} [Field K] (P : Pair K ℂ) (D : Type) [DivisionRing D] [Algebra P.E D]

/-- The standard interpretation of D as the rational endomorphism algebra.
No rank, centrality, tangent representation, or splitting is assumed. -/
structure RationalModel where
  emb : EndZ P → D
  inj : Function.Injective emb
  one : ∀ f, f.val = 𝟙 _ → emb f = 1
  add : ∀ f g h, h.val = f.val * g.val → emb h = emb f + emb g
  mul : ∀ f g h, h.val = g.val ≫ f.val → emb h = emb f * emb g
  ctr : ∀ e : P.A.Centre, emb ⟨e.val, e.property.1⟩ = algebraMap P.E D (P.toImageField e)
  den : ∀ x : D, ∃ (n : ℕ) (f : EndZ P), n ≠ 0 ∧ emb f = n • x

variable {P D} {d : ℕ} {τ : K →+* ℂ}
namespace RationalModel
variable (R : RationalModel P D)

theorem isCent {x : D} {n : ℕ} {f : EndZ P} (hx : x ∈ Subalgebra.center P.E D)
    (hf : R.emb f = n • x) : ∀ g, IsMonHom g → f.1 ≫ g = g ≫ f.1 := by
  have hc (g : P.A.X ⟶ P.A.X) (hg : IsMonHom g) : f.1 ≫ g = g ≫ f.1 := by
    have : IsMonHom f.1 := f.2
    let y : EndZ P := ⟨g, hg⟩
    let a : EndZ P := ⟨f.1 ≫ g, inferInstance⟩
    let b : EndZ P := ⟨g ≫ f.1, inferInstance⟩
    have he : R.emb a = R.emb b := by
      rw [R.mul y f a rfl, R.mul f y b rfl, hf, mul_smul_comm, smul_mul_assoc,
        (Subalgebra.mem_center_iff.mp hx) (R.emb y)]
    exact congrArg Subtype.val (R.inj he)
  exact hc

include R in
theorem central [CharZero D] : Algebra.IsCentral P.E D := by
  constructor
  intro x hx
  obtain ⟨n, f, hn, hf⟩ := R.den x
  have hc := R.isCent hx hf
  let e : P.A.Centre := ⟨f.val, f.property, hc⟩
  have he : R.emb f = algebraMap P.E D (P.toImageField e) := R.ctr e
  apply Algebra.mem_bot.mpr
  refine ⟨(n : P.E)⁻¹ * P.toImageField e, ?_⟩
  rw [map_mul, map_inv₀, map_natCast, ← he, hf, nsmul_eq_mul, ← _root_.mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), _root_.one_mul]

/-- In coordinates from EndRank the image of the integral endomorphisms
is a free abelian group of the stated rank in D. -/
theorem lattice {N : ℕ} (h : P.A.EndRank N) :
    ∃ a : (Fin N → ℤ) →ₗ[ℤ] D, Function.Injective a ∧
      (∀ z, ∃ f, R.emb f = a z) ∧ (∀ f : EndZ P, R.emb f ∈ LinearMap.range a) := by
  obtain ⟨b, hb, hmem⟩ := h
  let u (z : Fin N → ℤ) : EndZ P := ⟨b (.ofAdd z), (hmem _).mp ⟨_, rfl⟩⟩
  have hu (x y : Fin N → ℤ) : R.emb (u (x + y)) = R.emb (u x) + R.emb (u y) :=
    R.add _ _ _ (b.map_mul (.ofAdd x) (.ofAdd y))
  let a : (Fin N → ℤ) →+ D := {
    toFun := R.emb ∘ u
    map_add' := hu
    map_zero' := by
      have he := hu 0 0
      rw [add_zero] at he
      exact (add_left_cancel ((add_zero _).trans he)).symm }
  refine ⟨a.toIntLinearMap, ?_, fun z => ⟨u z, rfl⟩, ?_⟩
  · intro x y he
    exact Multiplicative.ofAdd.injective (hb (congrArg Subtype.val (R.inj he)))
  · intro f
    obtain ⟨x, hx⟩ := (hmem f.val).mpr f.property
    exact ⟨x.toAdd, congrArg R.emb (Subtype.ext hx)⟩

include R in
theorem basis [CharZero D] {N : ℕ} (a : (Fin N → ℤ) →ₗ[ℤ] D) (ha : Function.Injective a)
    (ha' : ∀ f : EndZ P, R.emb f ∈ LinearMap.range a) :
    ∃ c : Basis (Fin N) ℚ D, ∀ i, c i = a (Pi.basisFun ℤ (Fin N) i) := by
  let b := Pi.basisFun ℤ (Fin N)
  let v := a ∘ b
  have hlin : LinearIndependent ℚ v :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp (b.linearIndependent.map' a
      (LinearMap.ker_eq_bot.mpr ha))
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    intro x _
    obtain ⟨n, f, hn, hf⟩ := R.den x
    obtain ⟨u, hu⟩ := ha' f
    have he : a u ∈ Submodule.span ℚ (Set.range v) := by
      rw [← b.sum_repr u, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      rw [← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (show a (b i) ∈ Set.range v from ⟨i, rfl⟩))
    rw [hu, hf, ← Nat.cast_smul_eq_nsmul ℚ] at he
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hn)).mp he
  exact ⟨Basis.mk hlin hsp, fun i => Basis.mk_apply _ _ _⟩

include R in
theorem rank [CharZero D] {N : ℕ} (h : P.A.EndRank N) :
    finrank ℚ D = N := by
  obtain ⟨a, ha, _, ha'⟩ := R.lattice h
  obtain ⟨c, _⟩ := R.basis a ha ha'
  rw [Module.finrank_eq_card_basis c, Fintype.card_fin]

include R in
theorem relative_rank [CharZero D] [NumberField P.E] (h : P.Index d) :
    finrank P.E D = d ^ 2 := by
  have hr := R.rank h
  rw [← Module.finrank_mul_finrank ℚ P.E D, mul_comm (d ^ 2)] at hr
  exact Nat.eq_of_mul_eq_mul_left finrank_pos hr

end RationalModel
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.RationalModel.central
#print axioms NumberFieldES.Lie.RationalModel.relative_rank
