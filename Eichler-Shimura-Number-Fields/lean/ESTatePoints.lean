import IntegralStageB
import ESPotentialTate
/-! Reduction modulo ℓ and faithfulness on geometric torsion points. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open NumberField Matrix Module CategoryTheory AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms
open CharactersWithLocalConditions (Fld Qb)
open scoped Classical TensorProduct
namespace NumberFieldES.Uniformization

abbrev Points {K : Type} [Field K] (B : AbelianVariety K) :=
  specAlong (algebraMap K (AlgebraicClosure K)) ⟶ B.X

abbrev Killed (A : Type) [Group A] (ℓ : ℕ) := {x : A // x ^ ℓ = 1}

variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}
    {ℓ : ℕ} [Fact ℓ.Prime]

private lemma mod_eq {x y : ℚ_[ℓ]} (hx : ‖(ℓ : ℚ_[ℓ]) * x‖ ≤ 1)
    (hy : ‖(ℓ : ℚ_[ℓ]) * y‖ ≤ 1)
    (e : PadicInt.toZMod (⟨_,hx⟩ : ℤ_[ℓ]) = PadicInt.toZMod (⟨_,hy⟩ : ℤ_[ℓ])) :
    ‖x - y‖ ≤ 1 := by
  let a : ℤ_[ℓ] := ⟨_,hx⟩
  let b : ℤ_[ℓ] := ⟨_,hy⟩
  have hab : a-b ∈ RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) := by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr e
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hab
  obtain ⟨u, hu⟩ := hab
  have hco : (ℓ : ℚ_[ℓ])*x - (ℓ : ℚ_[ℓ])*y = (ℓ : ℚ_[ℓ]) * u := by
    have he := congrArg (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) hu
    simpa only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_natCast] using he
  rw [← mul_sub] at hco
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  rw [mul_left_cancel₀ hl hco]
  exact u.property

omit [NumberField K] in
theorem killed_injection (T : Tate ℓ B) :
    Nonempty (Killed (Points B) ℓ ↪ (Fin T.N → ZMod ℓ)) := by
  have hl (x : Killed (Points B) ℓ) : ∃ v, T.p (.ofAdd v) = x.val := by
    obtain ⟨v, hv⟩ := (T.range x.val).mpr ⟨1, by rw [pow_one]; exact x.property⟩
    exact ⟨v.toAdd,hv⟩
  choose f hf using hl
  have hb (x : Killed (Points B) ℓ) (i : Fin T.N) : ‖(ℓ : ℚ_[ℓ]) * f x i‖ ≤ 1 := by
    have hp : T.p (.ofAdd (ℓ • f x)) = 1 := by
      rw [ofAdd_nsmul, map_pow, hf]
      exact x.property
    simpa only [Pi.smul_apply, nsmul_eq_mul] using (T.ker _).mp hp i
  refine ⟨⟨fun x i => PadicInt.toZMod (⟨_,hb x i⟩ : ℤ_[ℓ]), ?_⟩⟩
  intro x y h
  have he : T.p (.ofAdd (f x - f y)) = 1 :=
    (T.ker _).mpr fun i => mod_eq (hb x i) (hb y i) (congrFun h i)
  rw [ofAdd_sub, map_div, hf, hf] at he
  exact Subtype.ext (div_eq_one.mp he)

omit [NumberField K] in
theorem tate_fix (T : Tate ℓ B) (σ : GaloisGroup K)
    (h : ∀ y : Points B, (∃ m : ℕ, y ^ ℓ ^ m = 1) →
        Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)) ≫ y.left = y.left) :
    T.ρ σ = 1 := by
  let M := (T.ρ σ).val.mulVecLin
  have he (v : Fin T.N → ℚ_[ℓ]) : T.p (.ofAdd (M v - v)) = 1 := by
    rw [ofAdd_sub, map_div, div_eq_one]
    apply Over.OverMorphism.ext
    exact (T.gal σ v).trans (h _ ((T.range _).mp ⟨_,rfl⟩))
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  rw [Units.val_one, one_mulVec]
  funext i
  change M v i = v i
  by_contra hn
  have hd : 0 < ‖M v i - v i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (1 / ‖M v i - v i‖)
  have hbound := (T.ker _).mp (he (a • v)) i
  rw [map_smul, ← smul_sub, Pi.smul_apply, smul_eq_mul, norm_mul, Pi.sub_apply] at hbound
  exact (not_lt.mpr hbound) ((div_lt_iff₀ hd).mp ha)

open MainClauses.ArithmeticGeometry (dual)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open WeilDeligneTheory (ptV)
open AutomorphicRepresentationsGL (plE)

theorem bound_ambient (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ g : ℕ, topologicalKrullDim A.X.left = g ∧
      Nonempty (Killed (Points A) ℓ ↪ (Fin (2*g) → ZMod ℓ)) := by
  obtain ⟨a, ε, r, ll⟩ := Results.words.2.1.2.2.1
  obtain ⟨g,ψ,D,W⟩ :=
    (Results.weights_zero_one_iff_abelian_varieties.2.1 a ε r ll K).1.2.1 A
  obtain ⟨_,T,hT,-⟩ := (W.modular.tate ℓ).1
  exact ⟨g,W.modular.dimension,by rw [← hT]; exact killed_injection T⟩

def fixed {L : Fld} [NumberField L] {B : AbelianVariety L}
    (w : Place L) (c : Qb ≃ₐ[L] AlgebraicClosure L) (y : Points B) : Prop :=
  ∀ σ ∈ (ptV L w).P.inertia Gal(Qb/L),
    Spec.map (CommRingCat.ofHom (c.autCongr σ : AlgebraicClosure L →+* AlgebraicClosure L)) ≫
      y.left = y.left

theorem good_of_torsion {L : Fld} [NumberField L] {A : AbelianVariety L}
    {w : Place L} (away : (ℓ : 𝓞 L) ∉ w.asIdeal)
    (c : Qb ≃ₐ[L] AlgebraicClosure L)
    (hf : ∀ y : Points A, (∃ m : ℕ, y ^ ℓ ^ m = 1) → fixed w c y) :
    GoodReductionAt A w := by
  obtain ⟨a, ε, r, ll⟩ := Results.words.2.1.2.2.1
  have forms := (Results.words.2.2.2.2.1 a ε r ll L L (RingEquiv.refl L)).1
  obtain ⟨g,ψ,D,W⟩ :=
    (Results.weights_zero_one_iff_abelian_varieties.2.1 a ε r ll L).1.2.1 A
  obtain ⟨ρ,hρ⟩ := (W.modular.tate ℓ).1
  have hH := (W.cohomology ℓ ρ hρ).1
  have hchart : MainClauses.ArithmeticGeometry.Field.IsChart (RingEquiv.refl L)
      c.autCongr := by
    refine ⟨c.toRingEquiv, fun a => c.commutes a, ?_⟩
    intro g z
    change c (g (c.symm (c z))) = c (g z)
    rw [c.symm_apply_apply]
  have hi := (W.places ℓ _ L _ _ hH hchart).2 w
  have hw : plE (RingEquiv.refl L) w = w := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    rw [(forms.places w).1]
    rfl
  rw [hw] at hi
  apply (hi.1 away _ (ptV L w).max ⟨(ptV L w).ov.symm⟩).mpr
  intro σ hσ
  obtain ⟨T,hT,hm⟩ := hρ
  have htriv : T.ρ (c.autCongr σ) = 1 :=
    tate_fix T _ (fun y hy => hf y hy σ hσ)
  have he : ρ (c.autCongr σ) = 1 := by
    apply Units.ext
    rw [hm, htriv, Units.val_one, Units.val_one]
    ext i j
    simp [Matrix.one_apply]
  change MainClauses.ArithmeticGeometry.inverseTranspose _ _ (ρ (c.autCongr σ)) = 1
  rw [he, map_one]

end NumberFieldES.Uniformization
