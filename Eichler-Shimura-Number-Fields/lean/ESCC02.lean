import ESDeter04

/-!
The product condition follows from the action of the adelic centre. We
use the unitary character and Frobenius clauses of the upstream global
correspondence. No choice of sign for a local reciprocity map is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField Filter
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (Hecke)
open AutomorphicTensorProduct (CF Isob satI)
open scoped Classical
namespace ESDeter
variable {k : Fld} [NumberField k]

theorem satake_prod_of_cc {D : LocalLanglandsTheory.Datum}
    (po : MainClauses.ArithmeticGeometry.Param.OverField D k)
    (joint : MainClauses.ArithmeticGeometry.Joint.Sums D k)
    {π : CF k} (hu : π.f.Unitary) (hω : π.f.IsCC (Hecke.one k)) :
    TrivialCentral π := by
  let A : {A : Isob k // AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = π.rk} :=
    ⟨{π}, by simpa [AutomorphicTensorProduct.Unit] using hu, by simp [AutomorphicTensorProduct.rank]⟩
  obtain ⟨b, hb⟩ := (po.bijection π.rk).sums
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (b A)
  have hpar : MainClauses.ArithmeticGeometry.Param.IsParameter {π} ρ := (hb A ρ).mp hρ.symm
  obtain ⟨e, he⟩ := po.characters
  let one : {χ : Hecke k // BaseChangeAndInduction.UH χ} :=
    ⟨Hecke.one k, by intro a; change ‖(1 : ℂ)‖ = 1; exact norm_one⟩
  have h1 : ∀ z, e one z = e one z * e one z := by
    apply ((he one).2.1 one one).mp
    apply MonoidHom.ext
    intro a
    change (1 : ℂˣ) = 1 * 1
    exact (one_mul _).symm
  have hdet := ((he one).2.2.2 π.rk ρ).2 π hpar |>.mp hω
  obtain ⟨hgood, hsat⟩ := joint.satake π.rk {π} ρ hpar
  filter_upwards [hgood] with v hv
  obtain ⟨z, hz⟩ := joint.frobenius v
  have ho : e one z = 1 := by
    apply mul_left_cancel (a := e one z)
    rw [mul_one]
    exact (h1 z).symm
  rw [← hsat v z hv hz]
  change (ρ z).val.charpoly.roots.prod = 1
  rw [← Matrix.det_eq_prod_roots_charpoly, hdet, ho]
  exact Matrix.det_one

theorem trivialCentral_of_isCC {π : CF k} (hu : π.f.Unitary) (hω : π.f.IsCC (Hecke.one k)) :
    TrivialCentral π := by
  have gc : MainClauses.ArithmeticGeometry.GlobalCorrespondence :=
    Results.cusp_forms_equiv_irreducible_representations.1.1.1
  obtain ⟨D, hD⟩ := gc.2.1
  have hname := ((Results.riemann_hypothesis_automorphic_and_sato_tate.2.2.1 k).2 D hD).1
  exact satake_prod_of_cc (gc.2.2 D hD k) hname.2.1 hu hω

end ESDeter
end
