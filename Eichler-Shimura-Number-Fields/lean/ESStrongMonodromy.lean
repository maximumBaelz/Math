import ESTateUnipotent

/-!
Nonzero monodromy implies irreducibility on every subgroup meeting
each cyclic subgroup in a positive power.  In particular no finite
base change acquires a one-dimensional constituent.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Matrix
open MainClauses.ArithmeticGeometry (IsIrreducible)

namespace NumberFieldES.TateAction
variable {G H K : Type} [Group G] [Group H] [Field K] [CharZero K]

private theorem transvection_pow {T : Matrix (Fin 2) (Fin 2) K}
    (h : (T - 1)^2 = 0) (n : ℕ) : T ^ n = 1 + (n : K) • (T - 1) := by
  have hm : (T - 1) * T = T - 1 := by
    rw [pow_two, mul_sub, mul_one, sub_eq_zero] at h
    exact h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, smul_mul_assoc, hm, Nat.cast_succ,
      add_smul, one_smul]
    abel

private theorem transvection_fixed {T : Matrix (Fin 2) (Fin 2) K}
    (h : (T - 1)^2 = 0) (n : ℕ) (hn : 0 < n) (v : Fin 2 → K) (c : K)
    (e : T^n *ᵥ v = c • v) : (T - 1) *ᵥ v = 0 := by
  have ht : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [transvection_pow h, add_mulVec, one_mulVec, smul_mulVec] at e
  have ee := congrArg (fun w => (T - 1) *ᵥ w) e
  simp only [mulVec_add, mulVec_smul, mulVec_mulVec, ← pow_two, h,
    zero_mulVec, smul_zero, add_zero] at ee
  by_cases hc : c = 1
  · rw [hc, one_smul, add_eq_left] at e
    exact (smul_eq_zero.mp e).resolve_left ht
  · have h' : (c - 1) • ((T - 1) *ᵥ v) = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact ee.symm
    exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc)

theorem irreducible_restriction {ρ : G →* GL (Fin 2) K}
    (hirr : IsIrreducible ρ) (u : G) (hu : (ρ u).val ≠ 1)
    (hnil : ((ρ u).val - 1)^2 = 0) (res : H →* G)
    (hp : ∀ g : G, ∃ n : ℕ, 0 < n ∧ ∃ a : H, res a = g ^ n) :
    IsIrreducible (ρ.comp res) := by
  refine ⟨by decide, fun W hw => ?_⟩
  by_cases hz : W = ⊥
  · exact Or.inl hz
  right
  by_contra ht
  have hf : Module.finrank K W = 1 := by
    have hp' := Submodule.one_le_finrank_iff.mpr hz
    have hl := W.finrank_lt ht
    simp only [Module.finrank_pi, Fintype.card_fin] at hl
    omega
  obtain ⟨x, hx, hnx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  let N := (ρ u).val - 1
  let V : Submodule K (Fin 2 → K) := {
    carrier := {v | ∀ g : G, N *ᵥ ((ρ g).val *ᵥ v) = 0}
    zero_mem' := fun g => by simp
    add_mem' := fun {v w} hv hw g => by
      rw [mulVec_add, mulVec_add, hv g, hw g, add_zero]
    smul_mem' := fun c v hv g => by rw [mulVec_smul, mulVec_smul, hv g, smul_zero]
  }
  have stable : ∀ g : G, ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V := by
    intro g v hv b
    rw [mulVec_mulVec v, ← Units.val_mul, ← map_mul]
    exact hv (b*g)
  have hxv : x ∈ V := by
    intro g
    obtain ⟨n, hn, a, ha⟩ := hp (g⁻¹ * u * g)
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hf (x := (⟨x,hx⟩ : W))
      (fun h => hnx (congrArg Subtype.val h)) (⟨_,hw a x hx⟩ : W)
    have hca : (ρ (res a)).val *ᵥ x = c • x := congrArg Subtype.val hc.symm
    have e : u ^ n * g = g * res a := by
      rw [ha]
      have h : SemiconjBy g (g⁻¹ * u * g) u := by unfold SemiconjBy; group
      exact (h.pow_right n).symm
    apply transvection_fixed hnil n hn _ c
    rw [mulVec_mulVec, ← Units.val_pow_eq_pow_val, ← map_pow,
      ← Units.val_mul, ← map_mul, e, map_mul, Units.val_mul,
      ← mulVec_mulVec, hca, mulVec_smul]
  have top : V = ⊤ := (hirr.2 V stable).resolve_left (fun h => hnx
    (by simpa [h] using hxv))
  apply hu
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective
  funext y
  have hy : y ∈ V := top ▸ Submodule.mem_top
  have h := hy (1 : G)
  simpa [N] using h

open SectionsAndComplements.Close.FunctorialLifts

theorem restriction_power {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] {res : Γ L →* Γ F} (hr : IsRestriction res) (g : Γ F) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Γ L, res a = g ^ n := by
  obtain ⟨j,hj⟩ := hr
  let t := j.toAlgHom.comp (IsScalarTower.toAlgHom F L (AlgebraicClosure L))
  let f (i : ℕ) := (g^i).toAlgHom.comp t
  obtain ⟨m,n,hmn,e⟩ : ∃ m n : ℕ, m < n ∧ f m = f n := by
    obtain ⟨m,n,hne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨m,n,h,e⟩
    · exact ⟨n,m,h,e.symm⟩
  have hfix (x : L) : (g^(n-m)) (t x) = t x := by
    apply (g ^ m).injective
    change (g^m * g^(n-m)) (t x) = (g^m) (t x)
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
    exact DFunLike.congr_fun e.symm x
  let b := ((j.trans (g^(n-m))).trans j.symm).toRingEquiv
  have hb (x : L) : b (algebraMap L _ x) = algebraMap L _ x := by
    change j.symm ((g^(n-m)) (t x)) = _
    rw [hfix]
    exact j.symm_apply_apply _
  let a : Γ L := AlgEquiv.ofRingEquiv (f := b) hb
  refine ⟨n-m, by omega, a, ?_⟩
  ext x
  obtain ⟨z,rfl⟩ := j.surjective x
  rw [hj]
  exact j.apply_symm_apply _

open NumberField
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.AbelGeometry
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open NumberFieldES.Upstream (Linked)

variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
    {ι : PadicAlgCl ℓ ≃+* ℂ} {ρ : AdicRepresentation k ℓ 2}

/-- The exact input clauses used in the argument, kept explicit for an
independent check of the deduction from the upstream theorem statements. -/
structure StrongInputs (r : Rec) (k : Fld) [NumberField k] : Prop where
  words : MainClauses.ArithmeticGeometry.Place.Words k
  compatibility : MainClauses.ArithmeticGeometry.Place.Compatibility r k
  transfers : MainClauses.ArithmeticGeometry.Model.Transfers r k
  complex (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ)
  galois (F : Type) [Field F] [NumberField F] : Galois r F

theorem StrongInputs.result (ll : IsLocalLanglandsData a ε r) : StrongInputs r k where
  words := Results.words.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 k
  compatibility := (Results.galois_to_automorphic a ε r ll k).1.2.1
  transfers := (Results.base_change_induction_strong_artin.1 a ε r ll k).1
  complex := (Results.weights_zero_one_iff_abelian_varieties.2.2.2.1 k).1.complex
  galois F _ _ := (Results.functoriality_all_representations.2.2.1.1 a ε r ll F).2.2.2.2.1

/-- Nontrivial local monodromy passes to an actual transvection on every
semisimple companion at a different residue characteristic. -/
theorem transvection_companion_from (inputs : StrongInputs r k)
    (hc : Corresponds r ι ρ ψ) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (hn : (ψ.fin v).N ≠ 0) :
    ∃ g : Γ k, (ρ g).val ≠ 1 ∧ ((ρ g).val - 1)^2 = 0 := by
  have words := inputs.words
  have compat := inputs.compatibility
  have h := compat ℓ _ ι _ ψ hc.1 hc.2.2.1 hc.2.2.2
  have w := (words.2.2 ℓ).2 _ _ hc.1.continuous
  obtain ⟨R,hR⟩ := (w.restriction v).1
  obtain ⟨V,hV⟩ := w.away v R hR away
  have hi := h.semisimple hc.2.1 v V ⟨R,hR,Or.inl ⟨away,hV⟩⟩
  have hn' : V.N ≠ 0 := by
    intro hz
    obtain ⟨X, hx, _⟩ := hi
    apply hn
    apply X.isUnit.mul_left_inj.mp
    simpa [hz] using hx
  obtain ⟨s,hs,hs'⟩ := local_unipotent hV hn'
  obtain ⟨g,hg⟩ := lift_element hR s
  exact ⟨g,hg ▸ hs,hg ▸ hs'⟩

variable (L : Type) [Field L] [NumberField L] [Algebra k L]

/-- A special finite factor forces cuspidality over every number field
extension. No ramification, central character, or index hypothesis is needed. -/
theorem base_cuspidal_from (inputs : StrongInputs r k)
    (link : Linked ε r P π ψ) (hn : (ψ.fin v).N ≠ 0) :
    (∃ χ : Fam L 2, ψ.Res χ) ∧ ∀ χ : Fam L 2, ψ.Res χ →
    ∃ σ : AutomorphicRepresentation.Rep L 2, σ.Cuspidal ∧ σ.Rec r χ := by
  obtain ⟨w,_,hw⟩ := link.system
  refine ⟨((inputs.transfers L 2 .univ).1 ψ hw.1).1,?_⟩
  intro χ hχ
  obtain ⟨l, hl, away⟩ := prime_away v
  let _ : Fact l.Prime := ⟨hl⟩
  obtain ⟨i⟩ := inputs.complex l
  obtain ⟨D, _, hD⟩ := link.belongs.2
  obtain ⟨d, ⟨t, ht⟩, _, hs⟩ := hD l i
  have H := hs t ht
  let R := MainClauses.ArithmeticGeometry.dual t.toMonoidHom
  have hirr : IsIrreducible R := H.cuspidal.mpr link.belongs.1
  have hrefl : ψ.Iso ψ :=
    ⟨fun _ => ⟨1,by simp,fun _ => by simp⟩,fun _ => ⟨Representation.Equiv.refl _⟩⟩
  have hss : MainClauses.ArithmeticGeometry.IsSemisimple R := by
    intro W hW
    rcases hirr.2 W hW with rfl | rfl
    · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
    · refine ⟨⊥, ?_, isCompl_top_bot⟩
      intro g w hwv
      rw [Submodule.mem_bot] at hwv ⊢
      simp [hwv]
  have hc : Corresponds r i R ψ :=
    ⟨H.geometric.1, hss, hw.1, (H.matching ψ hw.1).mpr hrefl⟩
  obtain ⟨g,hg,hnil⟩ := transvection_companion_from inputs hc away hn
  have G := inputs.galois k
  obtain ⟨⟨res,hr⟩,hu⟩ := ((G l 2 i).2 R ψ hc).restriction L
  have hχ' := ((hu res hr).1 χ).mpr hχ
  have irr := irreducible_restriction hirr g hg hnil res (restriction_power hr)
  exact (((inputs.galois L l 2 i).1.cuspidal _ χ hχ'.1 hχ'.2.1 hχ'.2.2.1 hχ'.2.2.2).2).mp irr


/-- In particular even the p-adic companions at the residue characteristic
of v remain irreducible over every finite extension. -/
theorem strong_companion_from (inputs : StrongInputs r k)
    (link : Linked ε r P π ψ) (hn : (ψ.fin v).N ≠ 0)
    (hc : Corresponds r ι ρ ψ) (res : Γ L →* Γ k)
    (hr : IsRestriction res) : IsIrreducible (ρ.comp res) := by
  obtain ⟨⟨χ,hχ⟩,h⟩ := base_cuspidal_from L inputs link hn
  have G := inputs.galois k
  have hc' := ((((G ℓ 2 ι).2 ρ ψ hc).restriction L).2 res hr).1 χ |>.mpr hχ
  exact (((inputs.galois L ℓ 2 ι).1.cuspidal _ χ hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2).2).mpr (h χ hχ)

theorem transvection_companion (ll : IsLocalLanglandsData a ε r)
    (hc : Corresponds r ι ρ ψ) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (hn : (ψ.fin v).N ≠ 0) :
    ∃ g : Γ k, (ρ g).val ≠ 1 ∧ ((ρ g).val - 1)^2 = 0 :=
  transvection_companion_from (StrongInputs.result ll) hc away hn

theorem base_cuspidal (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hn : (ψ.fin v).N ≠ 0) :
    (∃ χ : Fam L 2, ψ.Res χ) ∧ ∀ χ : Fam L 2, ψ.Res χ →
    ∃ σ : AutomorphicRepresentation.Rep L 2, σ.Cuspidal ∧ σ.Rec r χ :=
  base_cuspidal_from L (StrongInputs.result ll) link hn

theorem strong_companion (ll : IsLocalLanglandsData a ε r)
    (link : Linked ε r P π ψ) (hn : (ψ.fin v).N ≠ 0)
    (hc : Corresponds r ι ρ ψ) (res : Γ L →* Γ k)
    (hr : IsRestriction res) : IsIrreducible (ρ.comp res) :=
  strong_companion_from L (StrongInputs.result ll) link hn hc res hr

end NumberFieldES.TateAction
#print axioms NumberFieldES.TateAction.strong_companion_from
#print axioms NumberFieldES.TateAction.base_cuspidal_from
#print axioms NumberFieldES.TateAction.restriction_power
#print axioms NumberFieldES.TateAction.irreducible_restriction
