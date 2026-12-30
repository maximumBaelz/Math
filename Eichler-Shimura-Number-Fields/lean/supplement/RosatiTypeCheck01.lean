import ESRosatiTrace

/- Type-conversion check only. Definitions below are extracted verbatim from
   the indicated upstream revision. No instance of StRosati is asserted. -/

noncomputable section
namespace ShtukaTheory.Abelian
open CategoryTheory AlgebraicGeometry MonObj

abbrev Qbar := AlgebraicClosure ℚ

abbrev GalQ := Gal(Qbar/ℚ)

structure IsPrimeOver (p : ℕ) (v : AbsoluteValue Qbar ℝ) : Prop where
  prime : p.Prime
  ultra : IsNonarchimedean v
  apply_eq : v p = (p : ℝ)⁻¹

def IsFrob (v : AbsoluteValue Qbar ℝ) (q : ℕ) (σ : GalQ) : Prop := ∀ a, v a ≤ 1 → v (σ a - a ^ q) < 1

structure AbelianVariety (K : Type) [Field K] where
  X : Over (Spec (.of K))
  [group : GrpObj X]
  [proper : IsProper X.hom]
  [integral : GeometricallyIntegral X.hom]

attribute [instance] AbelianVariety.group AbelianVariety.proper AbelianVariety.integral

variable {K L : Type} [Field K] [Field L] [Algebra K L]

variable (K L) in
abbrev specOver : Over (Spec (.of K)) := .mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

def specAut (σ : Gal(L/K)) : specOver K L ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : L →+* L))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a

variable {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [AddCommGroup W] [Module ℚ_[ℓ] W]

structure TateModule (A : AbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(L/K) V) where
  point : V → (specOver K L ⟶ A.X)
  point_add (a b) : point (a + b) = point a * point b
  range (P) : (∃ a, point a = P) ↔ ∃ n : ℕ, P ^ ℓ ^ n = 1
  kernel : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ_[ℓ] V), ∀ a, point a = 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1
  galois (σ a) : point (ρ σ a) = specAut σ ≫ point a

def TateModule.Induces {A B : AbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V}
    {τ : Representation ℚ_[ℓ] Gal(L/K) W} (S : TateModule A ρ) (T : TateModule B τ) (φ : A.X ⟶ B.X)
    (f : V →ₗ[ℚ_[ℓ]] W) : Prop :=
  ∀ a, S.point a ≫ φ = T.point (f a)

end ShtukaTheory.Abelian

end

namespace Weights.Statement
noncomputable section
variable (ℓ : ℕ) [Fact ℓ.Prime]

def χ {K L : Type} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) : ℚ_[ℓ] :=
  (cyclotomicCharacter L ℓ σ.toRingEquiv : ℤ_[ℓ])
end
end Weights.Statement

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open CategoryTheory Filter ShtukaTheory.Abelian
open Weights.Statement (NumberFieldGaloisGroup Place IsFrobeniusAt χ)


def StRosati : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin n → ℚ_[ℓ])) (S : TateModule A ρ),
    ∃ ψ : LinearMap.BilinForm ℚ_[ℓ] (Fin n → ℚ_[ℓ]), ψ.IsAlt ∧ ψ.Nondegenerate ∧
      (∀ σ a b, ψ (ρ σ a) (ρ σ b) = χ ℓ σ * ψ a b) ∧
      ∀ φ f, IsMonHom φ → S.Induces S φ f → f ≠ 0 → ∃ (φ' : A.X ⟶ A.X) (f' : Module.End ℚ_[ℓ] _) (m : ℕ) (t : ℚ),
        IsMonHom φ' ∧ m ≠ 0 ∧ S.Induces S φ' (m • f') ∧ (∀ a b, ψ (f a) b = ψ a (f' b)) ∧
        0 < t ∧ LinearMap.trace _ _ (f * f') = t


end AbelianMotives.ClassicalResults₂
end

noncomputable section
namespace MainClauses.AbelianCuspForms.Bridge

section varieties
variable {K : Type} [Field K]

abbrev toCol (A : ShtukaTheory.Abelian.AbelianVariety K) : MainClauses.AbelianCuspForms.AbelianVariety K :=
  @MainClauses.AbelianCuspForms.AbelianVariety.mk K _ A.X A.group A.proper A.integral

abbrev toAbelianVarietyModel (A : MainClauses.AbelianCuspForms.AbelianVariety K) : ShtukaTheory.Abelian.AbelianVariety K :=
  @ShtukaTheory.Abelian.AbelianVariety.mk K _ A.X A.grp A.isProper A.geomIntegral

variable {L : Type} [Field L] [Algebra K L] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  {ρ : Representation ℚ_[ℓ] (L ≃ₐ[K] L) V}

def tateToCol {A : ShtukaTheory.Abelian.AbelianVariety K} (S : ShtukaTheory.Abelian.TateModule A ρ) : MainClauses.AbelianCuspForms.TateModule (toCol A) ρ :=
  ⟨S.point, S.point_add, S.range, S.kernel, S.galois⟩

def tateModuleToModel {A : MainClauses.AbelianCuspForms.AbelianVariety K} (S : MainClauses.AbelianCuspForms.TateModule A ρ) : ShtukaTheory.Abelian.TateModule (toAbelianVarietyModel A) ρ :=
  ⟨S.point, S.point_add, S.range, S.kernel, S.galois⟩

def tateModuleOfModel {A : MainClauses.AbelianCuspForms.AbelianVariety K} (S : ShtukaTheory.Abelian.TateModule (toAbelianVarietyModel A) ρ) : MainClauses.AbelianCuspForms.TateModule A ρ :=
  ⟨S.point, S.point_add, S.range, S.kernel, S.galois⟩
end varieties


end MainClauses.AbelianCuspForms.Bridge
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NumberFieldES.Definite
open MainClauses.AbelianCuspForms.Bridge (toAbelianVarietyModel tateModuleToModel)

theorem rosati_transfer (h : AbelianMotives.ClassicalResults₂.StRosati) : RosatiStatement := by
  intro K _ _ A ℓ _ n ρ S
  exact h K (toAbelianVarietyModel A) ℓ n ρ (tateModuleToModel S)

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.rosati_transfer
