import ESMain

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (WD LF Rec Irr lf EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open scoped Classical

namespace NumberFieldES.TateAction
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry (dual)
open LocalCorrespondence.LF (deg)
open NumberFieldES.Upstream (Linked inertia_power)
open scoped TensorProduct
variable {x : LF}
variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {R : Gal(x.Kb/x.K) →* GL (Fin 2) (PadicAlgCl ℓ)}
variable {V : WeilDeligne x (PadicAlgCl ℓ) 2}

private theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl

private theorem deg_zpow (a : x.W) (n : ℤ) : deg (a ^ n) = n * deg a := by
  simp [deg]

private theorem deg_pow_zero {s : x.W} (hs : deg s = 0) (n : ℕ) : deg (s ^ n) = 0 := by
  rw [← zpow_natCast, deg_zpow, hs, mul_zero]


private theorem square_zero {K : Type} [Field K] [CharZero K]
    {A : Matrix (Fin 2) (Fin 2) K} (ha : IsNilpotent A) : A ^ 2 = 0 := by
  have hn : IsNilpotent (Matrix.toLinAlgEquiv' A) := ha.map Matrix.toLinAlgEquiv'
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_pow, map_zero]
  simpa [hn.charpoly_eq_X_pow_finrank] using (Matrix.toLinAlgEquiv' A).aeval_self_charpoly

/-- The tame additive parameter can be kept nonzero while killing the
finite inertia action of the Weil representation. -/
private theorem inertia_parameter (V : WeilDeligne x (PadicAlgCl ℓ) 2)
    (t : x.W → PadicAlgCl ℓ)
    (hadd : ∀ a b, deg a = 0 → deg b = 0 → t (a * b) = t a + t b)
    {s : x.W} (hs : deg s = 0) (ht : t s ≠ 0) :
    ∃ u : x.W, deg u = 0 ∧ t u ≠ 0 ∧ V.ρ u = 1 := by
  obtain ⟨n, hn, he⟩ := inertia_power V hs
  have hpow (i : ℕ) : t (s ^ i) = (i : PadicAlgCl ℓ) * t s := by
    induction i with
    | zero =>
      have h := hadd 1 1 rfl rfl
      simp at h
      simpa using h
    | succ i ih =>
      rw [pow_succ, hadd _ _ (deg_pow_zero hs i) hs, ih, Nat.cast_succ, add_mul, one_mul]
  refine ⟨s ^ n, deg_pow_zero hs n, ?_, he⟩
  rw [hpow]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') ht


/-- Nonzero monodromy produces a genuine unipotent element on the given
local Galois representation. -/
theorem local_unipotent (h : IsGrothendieck R V) (hn : V.N ≠ 0) :
    ∃ σ, (R σ).val ≠ 1 ∧ ((R σ).val - 1)^2 = 0 := by
  obtain ⟨Φ, t, _, hadd, _, ⟨s, hs, ht⟩, hR⟩ := h
  obtain ⟨u, hu, htu, hρu⟩ := inertia_parameter V t hadd hs ht
  have h2 : (t u • V.N)^2 = 0 := by rw [smul_pow, square_zero V.nil, smul_zero]
  have hRu : (R u.1.1).val = 1 + t u • V.N := by
    simpa [hρu, IsNilpotent.exp_eq_sum h2, Finset.sum_range_succ] using hR 0 u hu
  refine ⟨u.1.1, ?_, ?_⟩
  · rw [hRu]
    exact fun he => hn ((smul_eq_zero.mp
      (add_left_cancel (he.trans (add_zero _).symm))).resolve_left htu)
  · rw [hRu, add_sub_cancel_left, h2]

variable {k : Fld} [NumberField k] {v : Place k}


private theorem lifts {B : Type} [Field B]
    (j i : AlgebraicClosure k →+* B)
    (h : ∀ a : k, i (algebraMap k _ a) = j (algebraMap k _ a)) :
    ∃ g : GaloisGroup k, ∀ z, j (g z) = i z := by
  let : Algebra (AlgebraicClosure k) B := j.toAlgebra
  let : Algebra k B := (j.comp (algebraMap k _)).toAlgebra
  let : IsScalarTower k (AlgebraicClosure k) B :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : AlgebraicClosure k →ₐ[k] B := { i with commutes' := h }
  exact ⟨f.restrictNormal' (AlgebraicClosure k),
    f.restrictNormal_commutes (AlgebraicClosure k)⟩

/-- The global representation contains every element of its local
restriction. This follows from normality of the algebraic closure. -/
theorem lift_element {t : GaloisGroup k →* GL (Fin 2) (PadicAlgCl ℓ)}
    {U : Gal((lf v).Kb/(lf v).K) →* GL (Fin 2) (PadicAlgCl ℓ)}
    (h : IsRestriction t v U) (s : Gal((lf v).Kb/(lf v).K)) :
    ∃ g : GaloisGroup k, U s = t g := by
  obtain ⟨j, hj, he⟩ := h
  have h : ∀ a : k, s (j (algebraMap k _ a)) = j (algebraMap k _ a) := by
    intro a
    rw [hj, s.commutes]
  obtain ⟨g, hg⟩ := lifts j (s.toRingEquiv.toRingHom.comp j) h
  exact ⟨g, he _ _ hg⟩

theorem global_unipotent {t : Rep k ℓ 2}
    {U : Gal((lf v).Kb/(lf v).K) →* GL (Fin 2) (PadicAlgCl ℓ)}
    {W : WeilDeligne (lf v) (PadicAlgCl ℓ) 2} {Y : WD (lf v) 2}
    {i : PadicAlgCl ℓ →+* ℂ} (hr : IsRestriction (dual t.toMonoidHom) v U)
    (h : IsGrothendieck U W) (hi : W.IsoAfter i 1 Y) (hn : Y.N ≠ 0) :
    ∃ g : GaloisGroup k, (t g).val ≠ 1 ∧ ((t g).val - 1)^2 = 0 := by
  have hn' : W.N ≠ 0 := by
    intro hz
    obtain ⟨X, hx, _⟩ := hi
    apply hn
    apply X.isUnit.mul_left_inj.mp
    simpa [hz] using hx
  obtain ⟨s, hs, hs'⟩ := local_unipotent h hn'
  obtain ⟨g, hg⟩ := lift_element hr s
  have he : (t g⁻¹).val = (U s).valᵀ := by
    rw [hg, map_inv]
    exact (transpose_transpose _).symm
  refine ⟨g⁻¹, ?_, ?_⟩
  · rw [he]
    exact fun h => hs (by rw [← transpose_transpose (U s).val, h, transpose_one])
  · rw [he, ← transpose_one (n := Fin 2) (α := PadicAlgCl ℓ), ← transpose_sub,
        ← transpose_pow, hs', transpose_zero]

theorem fixed_vector {Ω : Type} [Field Ω] (A : Matrix (Fin 2) (Fin 2) Ω)
    (hn : A ≠ 1) (h : (A-1)^2 = 0) :
    ∃ x : Fin 2 → Ω, x ≠ 0 ∧ A *ᵥ x = x := by
  obtain ⟨y, hy⟩ : ∃ y, (A-1) *ᵥ y ≠ 0 := by
    by_contra! h0
    apply sub_ne_zero.mpr hn
    apply Matrix.mulVec_injective
    funext y
    rw [h0, zero_mulVec]
  refine ⟨_, hy, ?_⟩
  have he : (A - 1) *ᵥ (A - 1) *ᵥ y = 0 := by
    rw [mulVec_mulVec, ← pow_two, h, zero_mulVec]
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at he
  exact he

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.global_unipotent
