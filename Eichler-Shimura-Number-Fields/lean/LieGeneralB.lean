import LieModelB
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open scoped Classical
namespace NumberFieldES.Lie
variable {K : Type} [Field K] (A : AbelianVariety K) (R : Type) [Ring R] [Algebra ℚ R]

abbrev IntegralEnd := {f : A.X ⟶ A.X // IsMonHom f}

/-- A model of the rational endomorphism algebra of an abelian variety.
The variety need not be simple and the target need not be a division ring. -/
structure RationalEnd where
  emb : IntegralEnd A → R
  inj : Function.Injective emb
  one : ∀ f, f.val = 𝟙 _ → emb f = 1
  add : ∀ f g h, h.val = f.val * g.val → emb h = emb f + emb g
  mul : ∀ f g h, h.val = g.val ≫ f.val → emb h = emb f * emb g
  den : ∀ x : R, ∃ (n : ℕ) (f : IntegralEnd A), n ≠ 0 ∧ emb f = n • x

namespace RationalEnd
variable {A R} {S : Type} [Ring S] [Algebra ℚ S] (M : RationalEnd A R) (N : RationalEnd A S)

theorem cn {n : ℕ} (hn : n ≠ 0) {x y : S} (h : n • x = n • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact smul_right_injective S (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0) h

def Rel (x : R) (y : S) : Prop :=
  ∃ (n : ℕ) (f : IntegralEnd A), n ≠ 0 ∧ M.emb f = n • x ∧ N.emb f = n • y

omit [Algebra ℚ R] in
theorem total (x : R) : ∃ y : S, Rel M N x y := by
  obtain ⟨n, f, hn, hf⟩ := M.den x
  refine ⟨(n : ℚ)⁻¹ • N.emb f, n, f, hn, hf, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]

variable [IsCommMonObj A.X]

theorem plus (f g : IntegralEnd A) :
    ∃ h, M.emb h = M.emb f + M.emb g ∧ N.emb h = N.emb f + N.emb g := by
  let x : Mon.mk A.X ⟶ Mon.mk A.X := { hom := f.val, isMonHom_hom := f.property }
  let y : Mon.mk A.X ⟶ Mon.mk A.X := { hom := g.val, isMonHom_hom := g.property }
  let h : IntegralEnd A := ⟨(x * y).hom, (x * y).isMonHom_hom⟩
  exact ⟨h, M.add _ _ _ rfl, N.add _ _ _ rfl⟩

theorem multiplied (f : IntegralEnd A) (n : ℕ) :
    ∃ h, M.emb h = n • M.emb f ∧ N.emb h = n • N.emb f := by
  induction n with
  | zero =>
    let h : IntegralEnd A := ⟨(1 : Mon.mk A.X ⟶ Mon.mk A.X).hom,
      (1 : Mon.mk A.X ⟶ Mon.mk A.X).isMonHom_hom⟩
    have he : h.val = h.val * h.val := (_root_.one_mul (1 : A.X ⟶ A.X)).symm
    have hm := M.add h h h he
    have hn := N.add h h h he
    rw [zero_smul, zero_smul]
    exact ⟨h, (add_left_cancel ((add_zero _).trans hm)).symm,
      (add_left_cancel ((add_zero _).trans hn)).symm⟩
  | succ n ih =>
    obtain ⟨h, hm, hn⟩ := ih
    obtain ⟨e, he, he'⟩ := plus M N h f
    exact ⟨e, by rw [he, hm, succ_nsmul], by rw [he', hn, succ_nsmul]⟩

theorem single {x : R} {y z : S} (hy : Rel M N x y) (hz : Rel M N x z) : y = z := by
  obtain ⟨n, f, hn, hf, hy⟩ := hy
  obtain ⟨m, g, hm, hg, hz⟩ := hz
  obtain ⟨u, hu, hu'⟩ := multiplied M N f m
  obtain ⟨v, hv, hv'⟩ := multiplied M N g n
  have he : M.emb u = M.emb v := by rw [hu, hv, hf, hg, smul_comm]
  have hh := congrArg N.emb (M.inj he)
  rw [hu', hv', hy, hz, smul_comm n m z] at hh
  exact cn hn (cn hm hh)

theorem rel_add {x y : R} {a b : S} (hx : Rel M N x a) (hy : Rel M N y b) :
    Rel M N (x + y) (a + b) := by
  obtain ⟨n, f, hn, hf, ha⟩ := hx
  obtain ⟨m, g, hm, hg, hb⟩ := hy
  obtain ⟨u, hu, hu'⟩ := multiplied M N f m
  obtain ⟨v, hv, hv'⟩ := multiplied M N g n
  obtain ⟨w, hw, hw'⟩ := plus M N u v
  refine ⟨n * m, w, Nat.mul_ne_zero hn hm, ?_, ?_⟩
  · rw [hw, hu, hv, hf, hg, smul_add, mul_smul, mul_smul, smul_comm m n x]
  · rw [hw', hu', hv', ha, hb, smul_add, mul_smul, mul_smul, smul_comm m n a]

omit [IsCommMonObj A.X] [Algebra ℚ R] [Algebra ℚ S] in
theorem rel_mul {x y : R} {a b : S} (hx : Rel M N x a) (hy : Rel M N y b) :
    Rel M N (x * y) (a * b) := by
  obtain ⟨n, f, hn, hf, ha⟩ := hx
  obtain ⟨m, g, hm, hg, hb⟩ := hy
  have : IsMonHom f.val := f.property
  have : IsMonHom g.val := g.property
  let u : IntegralEnd A := ⟨g.val ≫ f.val, inferInstance⟩
  refine ⟨n * m, u, Nat.mul_ne_zero hn hm, ?_, ?_⟩
  · rw [M.mul f g u rfl, hf, hg, smul_mul_assoc, mul_smul_comm, mul_smul]
  · rw [N.mul f g u rfl, ha, hb, smul_mul_assoc, mul_smul_comm, mul_smul]

theorem unique :
    ∃! u : R ≃ₐ[ℚ] S, ∀ f, u (M.emb f) = N.emb f := by
  choose t ht using total M N
  have hon (f : IntegralEnd A) : t (M.emb f) = N.emb f :=
    single M N (ht _) ⟨1, f, one_ne_zero, (one_smul ℕ _).symm, (one_smul ℕ _).symm⟩
  have hadd (x y : R) : t (x + y) = t x + t y := single M N (ht _) (rel_add M N (ht x) (ht y))
  let u : R ≃+* S := {
    toFun := t
    invFun := fun y => (total N M y).choose
    left_inv := by
      intro x
      obtain ⟨n, f, hn, hx, hy⟩ := ht x
      exact single N M (total N M _).choose_spec ⟨n, f, hn, hy, hx⟩
    right_inv := by
      intro y
      obtain ⟨n, f, hn, hy, hx⟩ := (total N M y).choose_spec
      exact single M N (ht _) ⟨n, f, hn, hx, hy⟩
    map_add' := hadd
    map_mul' := fun x y => single M N (ht _) (rel_mul M N (ht x) (ht y)) }
  let e : R ≃ₐ[ℚ] S := AlgEquiv.ofRingEquiv (f := u) (fun x => u.toRingHom.toRatAlgHom.commutes x)
  have he (f : IntegralEnd A) : e (M.emb f) = N.emb f := hon f
  refine ⟨e, he, ?_⟩
  intro v hv
  apply AlgEquiv.ext
  intro x
  obtain ⟨n, f, hn, hf⟩ := M.den x
  apply cn hn
  rw [← map_nsmul, ← map_nsmul, ← hf, hv, he]
end RationalEnd
end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.RationalEnd.unique