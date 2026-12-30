import Def08
import ESTateAction
import LieCocharA

/-!
This is the statement of the gln Rosati theorem in the equivalent
MainClauses.AbelianCuspForms coordinates of the challenge file. Its
proof is an input. The original declaration uses a parallel namespace
ShtukaTheory.Abelian, with the same fields for the variety and Tate module.

constantterm/gln, tree 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474
Motives/AbelianVarieties/ClassicalResults/AbelianVarieties/
  TateModule/Statements.lean 964b0aeda396bc5cab99e04587af552f7d1f8e33
  Rosati/Main.lean 1fab266dd9d76cb8062cfb618d705f3a8457c4b7
Motives/Shtukas/AbelianVarieties/Statement/TateModule.lean
  69839fccde6175ed323fbeac42faa2e5e50251ea
Motives/Weights/Statement.lean d8ca478e6b73a3b3cb7fb34aef1ad0c6535eb07c
-/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open NumberField CategoryTheory AlgebraicGeometry Matrix
set_option backward.isDefEq.respectTransparency false
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelGeometry (Comparison)
open NumberFieldES.Lie
namespace NumberFieldES.Definite

def chi (ℓ : ℕ) [Fact ℓ.Prime] {K L : Type} [Field K] [Field L] [Algebra K L]
    (σ : Gal(L/K)) : ℚ_[ℓ] :=
  (cyclotomicCharacter L ℓ σ.toRingEquiv : ℤ_[ℓ])

def RosatiStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ),
    ∃ ψ : LinearMap.BilinForm ℚ_[ℓ] (Fin n → ℚ_[ℓ]), ψ.IsAlt ∧ ψ.Nondegenerate ∧
      (∀ σ a b, ψ (ρ σ a) (ρ σ b) = chi ℓ σ * ψ a b) ∧
      ∀ φ f, IsMonHom φ → S.Induces S φ f → f ≠ 0 →
        ∃ (φ' : A.X ⟶ A.X) (f' : Module.End ℚ_[ℓ] _) (m : ℕ) (t : ℚ),
          IsMonHom φ' ∧ m ≠ 0 ∧ S.Induces S φ' (m • f') ∧
          (∀ a b, ψ (f a) b = ψ a (f' b)) ∧ 0 < t ∧ LinearMap.trace _ _ (f * f') = t

variable {k : Type} [Field k] [NumberField k] {P : Pair k ℂ}
    {ℓ : ℕ} [Fact ℓ.Prime] {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

def linearRep {X : AbelianVariety k} (T : Tate ℓ X) :
    Representation ℚ_[ℓ] (GaloisGroup k) (Fin T.N → ℚ_[ℓ]) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp T.ρ)

open MonObj in
def asModule {X : AbelianVariety k} (T : Tate ℓ X) : TateModule X (linearRep T) where
  point x := T.p (.ofAdd x)
  point_add a b := map_mul T.p (.ofAdd a) (.ofAdd b)
  range P := by
    rw [←T.range]
    exact ⟨fun ⟨a,h⟩ => ⟨.ofAdd a,h⟩,fun ⟨a,h⟩ => ⟨a.toAdd,h⟩⟩
  kernel := ⟨T.N, Pi.basisFun _ _, fun a => by simpa using T.ker a⟩
  galois σ x := by
    apply Over.OverMorphism.ext
    exact T.gal σ x

theorem form_of_rosati (st : RosatiStatement) (M : RationalModel P D)
    (T : Tate ℓ P.A) [Nonempty (Fin T.N)] (hc : Comparison k) (hi : P.Index 2) :
    ∃ (A : D →+* Module.End ℚ_[ℓ] (Fin T.N → ℚ_[ℓ]))
      (ψ : LinearMap.BilinForm ℚ_[ℓ] (Fin T.N → ℚ_[ℓ])) (J : D → D),
      (∀ f : EndZ P, (asModule T).Induces (asModule T) f.val (A (M.emb f))) ∧
      ψ.IsAlt ∧ ψ.Nondegenerate ∧
      (∀ g u v, ψ (linearRep T g u) (linearRep T g v) = chi ℓ g * ψ u v) ∧
      Nonempty (RationalForm D J) ∧ ∀ d u v, ψ (A d u) v = ψ u (A (J d) v) := by
  obtain ⟨ψ,ha,hn,hσ,hst⟩ := st k P.A ℓ T.N (linearRep T) (asModule T)
  obtain ⟨I,hI,_⟩ := TateAction.raw T hc
  obtain ⟨R,hR⟩ := RawAction.rational M I hi
  let A : D →+* Module.End ℚ_[ℓ] (Fin T.N → ℚ_[ℓ]) :=
    Matrix.toLinAlgEquiv'.toRingHom.comp R.toRingHom
  have aux (f : EndZ P) : (asModule T).Induces (asModule T) f.val (A (M.emb f)) := by
    intro u
    change T.p (.ofAdd u) ≫ f.val = T.p (.ofAdd (R (M.emb f) *ᵥ u))
    rw [hR, hI]
  have he (x : D) : ∃ (y : D) (q : ℚ),
      (∀ u v, ψ (A x u) v = ψ u (A y v)) ∧ (x ≠ 0 → 0 < q) ∧
      LinearMap.trace ℚ_[ℓ] _ (A x * A y) = q := by
    by_cases hx : x = 0
    · subst x
      exact ⟨0,0,by simp⟩
    obtain ⟨n,f,hne,hf⟩ := M.den x
    have n0 : (n : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hne
    have en : A (M.emb f) = (n : ℚ_[ℓ]) • A x := by
      rw [hf,map_nsmul,Nat.cast_smul_eq_nsmul]
    have ne : A (M.emb f) ≠ 0 := by
      rw [en]
      exact smul_ne_zero n0 (fun h => hx (A.injective (h.trans (map_zero A).symm)))
    obtain ⟨φ',f',m,t,hφ',hm,hf',hadj,ht,htr⟩ :=
      hst f.val (A (M.emb f)) f.property (aux f) ne
    let f₁ : EndZ P := ⟨φ',hφ'⟩
    have em : A (M.emb f₁) = m • f' := by
      apply LinearMap.toMatrix'.injective
      apply TateAction.p_detects T
      intro a
      rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
      exact ((aux f₁) a).symm.trans (hf' a)
    let y : D := ((m:D) * (n:D))⁻¹ * M.emb f₁
    have clear : m • n • y = M.emb f₁ := by
      rw [nsmul_eq_mul,nsmul_eq_mul, ←mul_assoc]
      exact mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hne)) _
    have ey : (n : ℚ_[ℓ]) • A y = f' := by
      apply smul_right_injective _ (show (m : ℚ_[ℓ]) ≠ 0 from Nat.cast_ne_zero.mpr hm)
      change (m : ℚ_[ℓ]) • (n : ℚ_[ℓ]) • A y = (m : ℚ_[ℓ]) • f'
      simp only [Nat.cast_smul_eq_nsmul]
      rw [← map_nsmul,← map_nsmul,clear,em]
    refine ⟨y, t / (n:ℚ)^2, ?_,fun _ => div_pos ht (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hne)),?_⟩
    · intro u v
      have e := hadj u v
      rw [en,← ey, LinearMap.smul_apply,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,
        map_smul,smul_eq_mul,smul_eq_mul] at e
      exact mul_left_cancel₀ n0 e
    · rw [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,eq_div_iff (pow_ne_zero 2 n0),mul_comm,←htr,
        en,←ey,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]
  obtain ⟨J,hJ,hb⟩ := form_of_adjoint A A.injective ψ ha hn he
  exact ⟨A,ψ,J,aux,ha,hn,hσ,hJ,hb⟩

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.form_of_rosati
