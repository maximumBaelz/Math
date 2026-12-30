import ESCentral
import ESTateConstituents
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open NumberField Module
open MainClauses.ArithmeticGeometry.AbelGeometry (Comparison)
open scoped Classical
namespace NumberFieldES.Definite
open NumberFieldES.Lie NumberFieldES.TateAction NumberFieldES.GoodReduction
variable {k : Type} [Field k] [NumberField k] {P : Pair k ℂ} {ℓ : ℕ} [Fact ℓ.Prime]
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

local notation "F" => PadicAlgCl ℓ
local notation "ι" => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
theorem tate_restrict (hc : Comparison k) (M : RationalModel P D) (T : Tate ℓ P.A)
    {lam : P.E →+* F} {t : Rep k ℓ 2}
    (j : Square F →ₗ[F] (Fin T.N → F)) (hi : Function.Injective j)
    (hg : ∀ σ x, j (fun a => (t σ).val *ᵥ x a) = (T.ρ σ).val.map ι *ᵥ j x)
    (he : ∀ y, y ∈ Set.range j ↔ ∀ (e : P.A.Centre) (X : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]),
      (∀ x, T.p (.ofAdd (X *ᵥ x)) = T.p (.ofAdd x) ≫ e.val) →
      X.map ι *ᵥ y = lam (P.toImageField e) • y)
    (A : D →+* Module.End ℚ_[ℓ] (Fin T.N → ℚ_[ℓ]))
    (hA : ∀ f : EndZ P, (asModule T).Induces (asModule T) f.val (A (M.emb f))) :
    ∃ a : D →+* Module.End F (Square F),
      (∀ d x, j (a d x) = (LinearMap.toMatrix' (A d)).map ι *ᵥ j x) ∧
      (∀ d σ x, a d (fun i => (t σ).val *ᵥ x i) = fun i => (t σ).val *ᵥ (a d x) i) ∧
      ∀ (e : P.E) x, a (algebraMap P.E D e) x = lam e • x := by
  let X : D →+* Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ] :=
    LinearMap.toMatrixAlgEquiv'.toRingHom.comp A
  let R : D →+* Module.End F (Fin T.N → F) :=
    Matrix.toLinAlgEquiv'.toRingHom.comp ((ι).mapMatrix.comp X)
  have hX (f : EndZ P) (x) : T.p (.ofAdd (X (M.emb f) *ᵥ x)) = T.p (.ofAdd x) ≫ f.val := by
    change T.p (.ofAdd (LinearMap.toMatrix' (A _) *ᵥ x)) = _
    rw [LinearMap.toMatrix'_mulVec]
    exact (hA f x).symm
  have hs (d : D) (x : Square F) : R d (j x) ∈ Set.range j := by
    apply (he _).mpr
    intro e Y hY
    let f : EndZ P := ⟨e.val,e.property.1⟩
    have hy : Y = X (algebraMap P.E D (P.toImageField e)) := by
      rw [←M.ctr e]
      exact p_detects T fun u => (hY u).trans (hX f u).symm
    have hcomm : Y * X d = X d * Y := by
      rw [hy,← map_mul,← map_mul,Algebra.commutes _ d]
    change Y.map ι *ᵥ ((X d).map ι *ᵥ j x) = _ • ((X d).map ι *ᵥ j x)
    rw [mulVec_mulVec,←Matrix.map_mul,hcomm,Matrix.map_mul,←mulVec_mulVec,
      (he _).mp ⟨x,rfl⟩ e Y hY,mulVec_smul]
  obtain ⟨a,ha⟩ := on_range j hi R hs
  have h (d : D) (x) : j (a d x) = (X d).map ι *ᵥ j x := ha d x
  refine ⟨a,h,?_,?_⟩
  · intro d σ x
    obtain ⟨n,f,hn,hf⟩ := M.den d
    obtain ⟨U,hU,hC⟩ := raw T hc
    have hu : U.act f = X (M.emb f) := p_detects T fun u => (hU f u).trans (hX f u).symm
    have com := hC f σ
    rw [hu,hf,map_nsmul,smul_mul_assoc,mul_smul_comm,←Nat.cast_smul_eq_nsmul ℚ_[ℓ],
      ←Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at com
    have eq := smul_right_injective _ (show (n:ℚ_[ℓ]) ≠ 0 from Nat.cast_ne_zero.mpr hn) com
    apply hi
    rw [h,hg,hg,h,mulVec_mulVec,mulVec_mulVec,← Matrix.map_mul,eq,Matrix.map_mul]
  · intro e x
    obtain ⟨n,f,hn,hf⟩ := M.den (algebraMap P.E D e)
    have cz : algebraMap P.E D e ∈ Subalgebra.center P.E D :=
      Subalgebra.mem_center_iff.mpr fun y => (Algebra.commutes e y).symm
    let z : P.A.Centre := ⟨f.val,f.property,M.isCent cz hf⟩
    have hz : P.toImageField z = n • e := by
      apply (algebraMap P.E D).injective
      rw [map_nsmul,←M.ctr]
      exact hf
    have eq := (he _).mp ⟨x,rfl⟩ z (X (M.emb f)) (hX f)
    rw [← h,hf,map_nsmul, hz,map_nsmul,LinearMap.smul_apply, map_nsmul,
        ← Nat.cast_smul_eq_nsmul F,← Nat.cast_smul_eq_nsmul F,smul_assoc] at eq
    apply hi
    rw [map_smul]
    exact smul_right_injective _ (show (n:F) ≠ 0 from Nat.cast_ne_zero.mpr hn) eq

theorem restricted_nondeg [NumberField P.E] (hc : Comparison k)
    (hdim : topologicalKrullDim P.A.X.left = (2 * finrank ℚ P.E : ℕ))
    (ht : ∀ l : P.E →+* F, ∃ t : Rep k ℓ 2, Constituent P.A (fun e => l (P.toImageField e)) 2 t)
    (T : Tate ℓ P.A) {lam : P.E →+* F}
    (j : Square F →ₗ[F] (Fin T.N → F)) (hi : Function.Injective j)
    (he : ∀ y, y ∈ Set.range j ↔ ∀ (e : P.A.Centre) (X : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ]),
      (∀ x, T.p (.ofAdd (X *ᵥ x)) = T.p (.ofAdd x) ≫ e.val) →
      X.map ι *ᵥ y = lam (P.toImageField e) • y)
    (B : LinearMap.BilinForm F (Fin T.N → F))
    (hb : ∀ y, (∀ x, B x y = 0) → y = 0)
    (hadj : ∀ e : P.A.Centre, ∃ X : Matrix (Fin T.N) (Fin T.N) ℚ_[ℓ],
      (∀ x, T.p (.ofAdd (X *ᵥ x)) = T.p (.ofAdd x) ≫ e.val) ∧
      ∀ x y, B (X.map ι *ᵥ x) y = B x (X.map ι *ᵥ y)) :
    ∀ y, (∀ x, B (j x) (j y) = 0) → y = 0 := by
  choose t ht' using fun i : P.E →ₐ[ℚ] F => ht i.toRingHom
  choose u hu _ he' using fun i => tate_summand hc T (ht' i)
  have hsur := tate_cover hc hdim T u hu he'
  intro y hy
  apply hi
  rw [map_zero]
  apply hb
  intro w
  obtain ⟨z,rfl⟩ := hsur w
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases eq : i = lam.toRatAlgHom
  · subst i
    have h := (he _).mpr (fun e X hX => he' lam.toRatAlgHom e X hX (z lam.toRatAlgHom))
    obtain ⟨x,hx⟩ := h
    rw [←hx]
    exact hy x
  · obtain ⟨e,ne⟩ := centre_distinguishes i lam.toRatAlgHom eq
    obtain ⟨X,hX,hs⟩ := hadj e
    have hw := hs (u i (z i)) (j y)
    rw [he' i e X hX, (he _).mp ⟨y,rfl⟩ e X hX, map_smul,LinearMap.smul_apply,
      map_smul,smul_eq_mul,smul_eq_mul] at hw
    exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero]; exact hw :
      (i (P.toImageField e) - lam (P.toImageField e)) * B (u i (z i)) (j y) = 0)).resolve_left
        (sub_ne_zero.mpr ne)

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.restricted_nondeg
#print axioms NumberFieldES.Definite.tate_restrict
