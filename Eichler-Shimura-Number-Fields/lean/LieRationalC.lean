import LieOrderB
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open Module
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] (P : Pair K ℂ) (B : Type) [Ring B] [Algebra P.E B]

structure IntegralAction where
  act : EndZ P → B
  one : ∀ f, f.val = 𝟙 _ → act f = 1
  add : ∀ f g h, h.val = f.val * g.val → act h = act f + act g
  mul : ∀ f g h, h.val = g.val ≫ f.val → act h = act f * act g
  ctr : ∀ e : P.A.Centre, act ⟨e.val, e.property.1⟩ = algebraMap P.E B (P.toImageField e)

variable {P B} {D : Type} [DivisionRing D] [Algebra P.E D] [CharZero D]
   (R : RationalModel P D) (A : IntegralAction P B) [Algebra ℚ B] {N : ℕ}
namespace IntegralAction

theorem add_end (h : P.A.EndRank N) (f g : EndZ P) : ∃ a : EndZ P, a.val = f.val * g.val := by
  obtain ⟨b, _, hi⟩ := h
  obtain ⟨x, hx⟩ := (hi f.val).mpr f.property
  obtain ⟨y, hy⟩ := (hi g.val).mpr g.property
  exact ⟨⟨b (x * y), (hi _).mp ⟨_, rfl⟩⟩, (b.map_mul x y).trans (congrArg₂ (· * ·) hx hy)⟩

theorem linear (h : P.A.EndRank N) : ∃ ρ : D →ₗ[ℚ] B, ∀ f, ρ (R.emb f) = A.act f := by
  obtain ⟨a, ha, hu, hv⟩ := R.lattice h
  choose u hu using hu
  have hadd (x y : Fin N → ℤ) : A.act (u (x + y)) = A.act (u x) + A.act (u y) := by
    obtain ⟨v, he⟩ := add_end h (u x) (u y)
    have e : R.emb (u (x + y)) = R.emb v := by
      rw [hu, map_add, R.add _ _ _ he, hu, hu]
    rw [R.inj e]
    exact A.add _ _ _ he
  let t : (Fin N → ℤ) →+ B := {
    toFun := A.act ∘ u
    map_add' := hadd
    map_zero' := by
      have he := hadd 0 0
      rw [add_zero] at he
      exact (add_left_cancel ((add_zero _).trans he)).symm }
  obtain ⟨c, hc⟩ := R.basis a ha hv
  let b := Pi.basisFun ℤ (Fin N)
  let ρ := c.constr ℚ (t ∘ b)
  have eq : (ρ.restrictScalars ℤ).comp a = t.toIntLinearMap := by
    apply b.ext
    intro i
    change ρ (a (Pi.basisFun ℤ (Fin N) i)) = t (b i)
    rw [← hc]
    exact c.constr_basis ℚ _ i
  refine ⟨ρ, fun f => ?_⟩
  obtain ⟨x, hx⟩ := hv f
  have he : ρ (a x) = A.act (u x) := DFunLike.congr_fun eq x
  rw [hx, R.inj ((hu x).trans hx)] at he
  exact he

/-- Extend the integral action to rational endomorphisms using EndRank.
The central action is recovered by clearing a scalar to a central integral map. -/
theorem rational (h : P.A.EndRank N) :
    ∃ ρ : D →ₐ[P.E] B, ∀ f, ρ (R.emb f) = A.act f := by
  obtain ⟨ρ, hρ⟩ := linear R A h
  have cn {n : ℕ} (hn : n ≠ 0) {x y : B} (he : n • x = n • y) : x = y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at he
    have hi : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have he' := congrArg ((n : ℚ)⁻¹ • ·) he
    simpa only [inv_smul_smul₀ hi] using he'
  have ho : ρ 1 = 1 := by
    let f : EndZ P := ⟨𝟙 _, inferInstance⟩
    rw [← R.one f rfl, hρ, A.one f rfl]
  have hm (x y : D) : ρ (x * y) = ρ x * ρ y := by
    obtain ⟨n, f, hn, hf⟩ := R.den x
    obtain ⟨m, g, hm, hg⟩ := R.den y
    have : IsMonHom f.val := f.property
    have : IsMonHom g.val := g.property
    let e : EndZ P := ⟨g.val ≫ f.val, inferInstance⟩
    have he := hρ e
    rw [R.mul f g e rfl, A.mul f g e rfl, ← hρ f, ← hρ g, hf, hg, map_nsmul, map_nsmul,
      smul_mul_assoc, mul_smul_comm, map_nsmul, map_nsmul, smul_mul_assoc, mul_smul_comm] at he
    exact cn hm (cn hn he)
  have hc (x : P.E) : ρ (algebraMap P.E D x) = algebraMap P.E B x := by
    obtain ⟨n, f, hn, hf⟩ := R.den (algebraMap P.E D x)
    have hcen : algebraMap P.E D x ∈ Subalgebra.center P.E D :=
      (Subalgebra.center P.E D).algebraMap_mem x
    let e : P.A.Centre := ⟨f.val, f.property, R.isCent hcen hf⟩
    have he : P.toImageField e = n • x := by
      apply (algebraMap P.E D).injective
      rw [← R.ctr, map_nsmul]
      exact hf
    apply cn hn
    rw [← map_nsmul, ← hf, hρ]
    exact (A.ctr e).trans (by rw [he, map_nsmul])
  exact ⟨{ toFun := ρ, map_one' := ho, map_zero' := map_zero ρ,
           map_add' := map_add ρ, map_mul' := hm, commutes' := hc }, hρ⟩
end IntegralAction
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.IntegralAction.rational