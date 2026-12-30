import Challenge

/-!
# A normalized exterior-square criterion in rank four

The input pair is attached to a rank-four automorphic family by the gln
weight-one correspondence. Its covariant Tate constituents have duals
matching that family. The same exterior-square lift tests all those
constituents. No condition on distinct weights occurs.

The final theorem invokes the pinned gln result. The dependency checks at
the end distinguish matrix duality from the statements imported via Challenge.
-/

set_option autoImplicit false

open NumberField Matrix
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open MainClauses.ArithmeticGeometry.FunctorialOperations (Examples IsExteriorPower IsAlgebraic)
open MainClauses.AbelianCuspForms (Constituent Pair Rep)
open SectionsAndComplements.Close.FunctorialLifts
open AutomorphicRepresentation (Fam)
open scoped Classical

namespace BrumerKramer

private theorem transpose_inverse_form {G E : Type} [Group G] [Field E]
    (t : G →* GL (Fin 4) E) (χ : G → E) (hc : ∀ g, χ g ≠ 0)
    (h : ∃ B : Matrix (Fin 4) (Fin 4) E, IsUnit B ∧ Bᵀ = -B ∧
      ∀ g, (t g).valᵀ * B * (t g).val = χ g • B) :
    ∃ J : Matrix (Fin 4) (Fin 4) E, IsUnit J ∧ Jᵀ = -J ∧
      ∀ g, (dual t g).valᵀ * J * (dual t g).val = (χ g)⁻¹ • J := by
  obtain ⟨_, ⟨B, rfl⟩, hs, hg⟩ := h
  refine ⟨↑B⁻¹, (B⁻¹).isUnit, ?_, ?_⟩
  · rw [Matrix.coe_units_inv, transpose_nonsing_inv, hs]
    apply Matrix.inv_eq_right_inv
    rw [neg_mul_neg, ← Matrix.coe_units_inv, Units.mul_inv]
  · intro g
    let : Invertible (χ g) := invertibleOfNonzero (hc g)
    have eq := congrArg (fun X : Matrix (Fin 4) (Fin 4) E => X⁻¹) (hg g)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc,
      Matrix.inv_smul _ _ (Matrix.isUnits_det_units B), invOf_eq_inv] at eq
    change ((↑(t g)⁻¹ : Matrix (Fin 4) (Fin 4) E)ᵀ)ᵀ * (↑(B⁻¹) : Matrix (Fin 4) (Fin 4) E) *
      (↑(t g)⁻¹ : Matrix (Fin 4) (Fin 4) E)ᵀ = (χ g)⁻¹ • (↑(B⁻¹) : Matrix (Fin 4) (Fin 4) E)
    rw [transpose_transpose, Matrix.coe_units_inv, Matrix.coe_units_inv, transpose_nonsing_inv]
    exact eq

variable {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The ordinary cyclotomic multiplier of the covariant Tate representation. -/
noncomputable def cyclo (ℓ : ℕ) [Fact ℓ.Prime] (g : Γ F) : PadicAlgCl ℓ :=
  algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter (AlgebraicClosure F) ℓ g.toRingEquiv)

/-- Duality inverts the similitude character and preserves the alternating sign. -/
theorem tate_dual_sign (t : AdicRepresentation F ℓ 4) :
    (∃ B, IsUnit B ∧ Bᵀ = -B ∧ ∀ g, (t g).valᵀ * B * (t g).val = cyclo ℓ g • B) ↔
    (∃ J, IsUnit J ∧ Jᵀ = ((-1 : ℤˣ) : ℤ) • J ∧
      ∀ g, (dual t g).valᵀ * J * (dual t g).val = tateCharacter F ℓ 1 g • J) := by
  have hc : ∀ g : Γ F, cyclo ℓ g ≠ 0 := fun g =>
    ((cyclotomicCharacter (AlgebraicClosure F) ℓ g.toRingEquiv).isUnit.map
      (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).ne_zero
  have hv : ∀ g : Γ F, tateCharacter F ℓ 1 g = (cyclo ℓ g)⁻¹ := by
    intro g
    simp [tateCharacter, cyclo]
  have dd : dual (dual t) = t := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact Matrix.transpose_transpose (t g).val
  simp only [hv, Units.val_neg, Units.val_one, neg_smul, one_smul]
  refine ⟨transpose_inverse_form t _ hc, fun h => ?_⟩
  have hh := transpose_inverse_form (dual t) (fun g => (cyclo ℓ g)⁻¹)
    (fun g => inv_ne_zero (hc g)) h
  simpa only [dd, inv_inv] using hh

variable [NumberField F] {a : LocalCorrespondence.ArtinMapFamily}
  {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

/-- Weight one on the Galois side gives a shift by one on the exterior square.
The pole is measured on the unitary normalization. -/
def ExteriorPole (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec)
    {n : ℕ} (Y : Fam F n) : Prop :=
  ∃ (Y₀ : Fam F n) (T : Multiset ℝ), Isobaric rec Y₀ {0} ∧
    IsTwist (-1) Y₀ Y ∧ HasPoles ε Y₀ T ∧ 0 ∈ T

private theorem fam_refl {n : ℕ} (ψ : Fam F n) : ψ.Iso ψ :=
  ⟨fun _ => ⟨1, by simp, fun _ => by simp⟩, fun _ => ⟨Representation.Equiv.refl _⟩⟩

/-- One rank-six lift works simultaneously for every matching dual Tate representation. -/
theorem exterior_iff_of_lifts (ex : Examples) (lifts : Lifts rec F) (squares : Squares ε rec F)
    (ψ : Fam F 4) (hψ : Isobaric rec ψ .univ)
    (π : AutomorphicRepresentation.Rep F 4) (hπ : π.Cuspidal) (hr : π.Rec rec ψ) :
    ∃ (r : GL (Fin 4) ℂ →* GL (Fin 6) ℂ) (Y : Fam F 6),
      IsExteriorPower 2 r ∧ IsLift r ψ Y ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (t : AdicRepresentation F ℓ 4),
      Corresponds rec ι (dual t) ψ →
      (ExteriorPole ε rec Y ↔ ∃ B, IsUnit B ∧ Bᵀ = -B ∧
        ∀ g, (t g).valᵀ * B * (t g).val = cyclo ℓ g • B) := by
  have hs : ∀ e : ℤˣ, ∃ (n : ℕ) (r : GL (Fin 4) ℂ →* GL (Fin n) ℂ),
      LGroupGaloisRepresentations.IsSquare e r ∧ IsAlgebraic r := by
    intro e
    unfold LGroupGaloisRepresentations.IsSquare
    by_cases h : e = 1
    · obtain ⟨r, hx⟩ := (ex 4 2).1.1
      exact ⟨_, r, by simpa only [h, ite_true] using hx, ((ex 4 2).1.2 _ r hx).2.1⟩
    · obtain ⟨r, hx⟩ := (ex 4 2).2.1.1
      exact ⟨_, r, by simpa only [h, ite_false] using hx, ((ex 4 2).2.1.2 _ r hx).2.1⟩
  choose m r hr' using hs
  have hl : ∀ e, ∃ Y : Fam F (m e), IsLift (r e) ψ Y := by
    intro e
    obtain ⟨Y, hY⟩ := (lifts _ _ (r e) ψ (hr' e).2 hψ).1
    exact ⟨Y, (hY _).mpr (fam_refl Y)⟩
  choose Y hY using hl
  have hyp := (((squares 4 ψ hψ).2 m r Y
    (fun e => ⟨(hr' e).1, hY e⟩)).2 π hπ hr).2
  have he : IsExteriorPower 2 (r (-1)) := by
    simpa [LGroupGaloisRepresentations.IsSquare, show (-1 : ℤˣ) ≠ 1 by decide]
      using (hr' (-1)).1
  have hm : m (-1) = 6 := ((ex 4 2).2.1.2 _ _ he).1
  rw [← hm]
  refine ⟨r (-1), Y (-1), he, hY (-1), ?_⟩
  intro ℓ _ ι t ht
  have hi := hyp ℓ ι (dual t) 1 (-1) ht
  rw [tate_dual_sign]
  simpa only [ExteriorPole, Int.cast_one] using hi

/-- Every constituent of a weight-one pair attached to this family gives the
same answer, even when the weights at infinity are repeated. -/
theorem exterior_iff_of_belongs
    (ex : Examples) (lifts : Lifts rec F) (squares : Squares ε rec F)
    {ψ : Fam F 4} {P : Pair F ℂ} (hb : Field.Belongs ε rec P ψ) :
    ∃ (r : GL (Fin 4) ℂ →* GL (Fin 6) ℂ) (Y : Fam F 6),
      IsExteriorPower 2 r ∧ IsLift r ψ Y ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (t : Rep F ℓ 4),
      Constituent P.A (fun e => ι.symm (P.φ e)) d t →
      (ExteriorPole ε rec Y ↔ ∃ B, IsUnit B ∧ Bᵀ = -B ∧
        ∀ g, (t g).valᵀ * B * (t g).val = cyclo ℓ g • B) := by
  obtain ⟨π,hπ,hr⟩ := hb.1
  obtain ⟨D,hw,hD⟩ := hb.2
  have hψ : Isobaric rec ψ .univ := by
    obtain ⟨n,m,σ,x,hn,Q,hs,_,ha,hq,hm⟩ := hw.main.isobaric.1
    exact ⟨n,m,σ,x,hn,Q,hs,fun _ => Set.mem_univ _,ha,hq,hm⟩
  obtain ⟨r,Y,he,hl,h⟩ := exterior_iff_of_lifts ex lifts squares ψ hψ π hπ hr
  refine ⟨r,Y,he,hl,?_⟩
  intro ℓ _ ι d t ht
  obtain ⟨d',_,hd',ht'⟩ := hD ℓ ι
  have hd : d = d' := (hd' _ _ t ht).2
  subst d'
  have hs := ht' t ht
  apply h ℓ ι t.toMonoidHom
  refine ⟨hs.geometric.1, ?_, hψ, (hs.matching ψ hψ).mpr (fam_refl _)⟩
  intro W hW
  rcases (hs.cuspidal.mpr hb.1).2 W hW with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, ?_, isCompl_top_bot⟩
    intro g w hw'
    rw [Submodule.mem_bot] at hw' ⊢
    simp [hw']

/-- Specialization to the relevant projections of the pinned gln functoriality theorem. -/
theorem exterior_iff
    (ll : LocalCorrespondence.IsLocalLanglandsData a ε rec)
    {ψ : Fam F 4} {P : Pair F ℂ} (hb : Field.Belongs ε rec P ψ) :
    ∃ (r : GL (Fin 4) ℂ →* GL (Fin 6) ℂ) (Y : Fam F 6),
      IsExteriorPower 2 r ∧ IsLift r ψ Y ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (t : Rep F ℓ 4),
      Constituent P.A (fun e => ι.symm (P.φ e)) d t →
      (ExteriorPole ε rec Y ↔ ∃ B, IsUnit B ∧ Bᵀ = -B ∧
        ∀ g, (t g).valᵀ * B * (t g).val = cyclo ℓ g • B) :=
  exterior_iff_of_belongs Results.functoriality_all_representations.2.1.1.2.1.2.2.2.1
    (Results.functoriality_all_representations.2.2.1.1 a ε rec ll F).2.1
    (Results.functoriality_all_representations.2.2.1.1 a ε rec ll F).2.2.1 hb

#print axioms tate_dual_sign
#print axioms IsLift
#print axioms HasPoles
#print axioms Field.Belongs
#print axioms exterior_iff_of_lifts
#print axioms exterior_iff_of_belongs
#print axioms Results.functoriality_all_representations
#print axioms exterior_iff

end BrumerKramer
