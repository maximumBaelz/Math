import ESWeilFibre

/-! The prime, residue degree, and arithmetic Frobenius at the actual prime. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open NumberField
open CharactersWithLocalConditions (G Zb Qb IsFrob)
open WeilDeligneTheory (Pt WeilDeligneRep₂)
attribute [-instance] WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
namespace NumberFieldES.Ramification

local instance : IsGalois ℚ Qb := absolute_galois
local instance ownField (x : Pt) : NumberField x.k where
  to_finiteDimensional := x.fd

/-- Simultaneous construction of the actual inertia image, arithmetic
Frobenius action and tame quotient from a Weil–Deligne parameter. -/
theorem weil_data (x : Pt) {Ω : Type} [Field Ω] (V : WeilDeligneRep₂ x.k x.P Ω 2) :
    let ρ := weilInertia x V
    ∃ (p f : ℕ) (F : G) (hF : IsFrob x.k x.P F),
      p.Prime ∧ (p : Zb) ∈ x.P ∧ 0 < f ∧ p ^ f = Ideal.absNorm x.v.asIdeal ∧
      let j := V.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)
      Finite ρ.range ∧ IsUnit j ∧
      ∃ (φ : MulAut ρ.range) (W : Subgroup ρ.range) (_ : W.Normal),
        IsPGroup p W ∧ IsCyclic (ρ.range ⧸ W) ∧
        (∀ u, QuotientGroup.mk' W (φ u) = (QuotientGroup.mk' W u) ^ (p ^ f)) ∧
        ∀ u : ρ.range, j * u.val.val = (φ u).val.val * j := by
  intro ρ
  let _ := x.max
  let _ : IsGalois x.k Qb := IsGalois.tower_top_of_isGalois ℚ x.k Qb
  obtain ⟨p, f, hpos, hI, hp, hq⟩ := Ideal.exists_prime_and_absNorm_eq_pow x.v.asIdeal
  have hP : (p : Zb) ∈ x.P := by
    rw [← map_natCast (algebraMap (𝓞 x.k) Zb), ← Ideal.mem_comap]
    change (p : 𝓞 x.k) ∈ x.P.under (𝓞 x.k)
    rwa [x.ov]
  obtain ⟨σ, hs⟩ := Frobenius.exists_at_prime (K := x.k) x.P
  let F : G := σ.restrictScalars ℚ
  have hF : IsFrob x.k x.P F :=
    ⟨(x.k.mem_fixingSubgroup_iff _).mpr (fun a ha => σ.commutes ⟨a, ha⟩), hs⟩
  refine ⟨p, f, F, hF, hp, hP, hpos, hq.symm, ?_⟩
  rw [← hq]
  exact weil_action x hp hP F hF V

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.weil_data