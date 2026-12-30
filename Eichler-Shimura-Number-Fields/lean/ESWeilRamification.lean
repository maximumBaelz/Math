import ESTameCharacter
import ESArtinWeight

/-!
# The actual inertia image and Frobenius action of a Weil–Deligne parameter

At the prime selected by the upstream data, smoothness gives a finite layer.
Its normal closure still kills the inertia action. The character on the first
graded piece at this level gives the tame quotient and its Frobenius law.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 250000
noncomputable section
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
open NumberField
open CharactersWithLocalConditions (Fld G Gal Qb Zb IsFrob)
open WeilDeligneTheory (Pt WeilDeligneRep₂)
open NumberFieldES.Conductor (J in_weil_group)
open scoped Pointwise Classical
namespace NumberFieldES.Ramification

local instance : IsGalois ℚ Qb := absolute_galois

attribute [-instance] WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
local instance (x : Pt) : NumberField x.k where
  to_finiteDimensional := x.fd

theorem frob_conj {x : Pt} {F : G} (hF : IsFrob x.k x.P F)
    (u : J x) : F * u.val * F⁻¹ ∈ J x := by
  have hq : 0 < Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) := by
    rw [x.ov]
    exact Nat.card_pos
  have hP := x.max
  have hs : F • x.P = x.P := by
    ext z
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have he : z - (F⁻¹ • z)^Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) ∈ x.P := by
      simpa using hF.2 (F⁻¹ • z)
    constructor
    · intro hz
      simpa using x.P.add_mem he (x.P.pow_mem_of_mem hz _ hq)
    · intro hz
      apply hP.isPrime.mem_of_pow_mem (Nat.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)))
      simpa using x.P.sub_mem hz he
  refine ⟨?_, Subgroup.mul_mem _ (Subgroup.mul_mem _ hF.1 u.property.2)
    (Subgroup.inv_mem _ hF.1)⟩
  change F * u.val * F⁻¹ ∈ x.P.inertia G
  rw [← hs, Ideal.inertia_smul]
  exact ⟨u.val, u.property.1, rfl⟩

/-- The first ramification group on a finite normal layer supplies the
wild part of any quotient through which inertia acts. -/
theorem tame_quotient (x : Pt) {p : ℕ} (hp : p.Prime) (hpI : (p : Zb) ∈ x.P)
    (F : G) (hF : IsFrob x.k x.P F)
    {Γ : Type} [Group Γ] (ρ : J x →* Γ) (hs : Function.Surjective ρ)
    (N : Fld) [FiniteDimensional ℚ N] (hk : ∀ u : J x, u.val ∈ Gal N → ρ u = 1)
    (φ : MulAut Γ)
    (hφ : ∀ u : J x, ρ ⟨F * u.val * F⁻¹, frob_conj (x := x) hF u⟩ = φ (ρ u)) :
    ∃ (W : Subgroup Γ) (_ : W.Normal), IsPGroup p W ∧ IsCyclic (Γ ⧸ W) ∧
      ∀ u, QuotientGroup.mk' W (φ u) =
        (QuotientGroup.mk' W u) ^ (Ideal.absNorm x.v.asIdeal) := by
  let L : Fld := IntermediateField.normalClosure ℚ N Qb
  let _ : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ N Qb
  let _ : NumberField L := ⟨⟩
  let _ : IsGalois ℚ L := IsGalois.normalClosure ℚ N Qb
  let _ := x.max
  let I := x.P.under (𝓞 L)
  have hmax : I.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal x.P
  have hI : I ≠ 0 := (I.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'
  let res : G →* Gal(L/ℚ) := AlgEquiv.restrictNormalHom L
  let s := res.comp (J x).subtype
  have act (g : G) (z : 𝓞 L) :
      algebraMap (𝓞 L) Zb ((res g) • z) = g • algebraMap (𝓞 L) Zb z :=
    RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply L g z.val)
  have hsin (u : J x) : s u ∈ I.inertia Gal(L/ℚ) := by
    apply Ideal.mem_inertia.mpr
    intro z
    change algebraMap (𝓞 L) Zb ((res u.val) • z - z) ∈ x.P
    rw [map_sub, act]
    exact Ideal.mem_inertia.mp u.property.1 _
  have hpr : (p : 𝓞 L) ∈ I := by
    change algebraMap (𝓞 L) Zb (p : 𝓞 L) ∈ x.P
    rwa [map_natCast]
  have hfr (z : 𝓞 L) : res F • z - z ^ Ideal.absNorm x.v.asIdeal ∈ I := by
    change algebraMap (𝓞 L) Zb (res F • z - z ^ Ideal.absNorm x.v.asIdeal) ∈ x.P
    rw [map_sub, act, map_pow]
    have hz := hF.2 (algebraMap (𝓞 L) Zb z)
    rw [x.ov] at hz
    exact hz
  have hq : 0 < Ideal.absNorm x.v.asIdeal :=
    lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm x.v)
  obtain ⟨χ, hw, hf⟩ := tame_character s hsin hI hp hpr (res F) hq hfr
  apply descend_character ρ hs χ _ φ
  · intro u
    refine ⟨⟨_, frob_conj (x := x) hF u⟩, hφ u, hf _ _ ?_⟩
    change res (F * u.val * F⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    rfl
  · intro u hu
    obtain ⟨e, he⟩ := hw u hu
    refine ⟨e, ?_⟩
    rw [← map_pow]
    apply hk
    apply IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure N)
    rw [Subgroup.coe_pow]
    let σ := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) (s u)
    apply (fixes_integers_iff L u.val (σ := σ)
      (fun z => AlgEquiv.restrictNormalHom_apply L u.val z.val) (p ^ e)).mp
    intro z
    have hi (m : ℕ) : σ^[m] z = (s u)^m • z := by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]; rfl
    rw [hi, he]

/-- The arithmetic Frobenius matrix itself normalizes the actual finite
image of inertia. This uses no presentation of the local Galois group. -/
theorem weil_action (x : Pt) {p : ℕ} (hp : p.Prime) (hpI : (p : Zb) ∈ x.P)
    (F : G) (hF : IsFrob x.k x.P F) {Ω : Type} [Field Ω]
    (V : WeilDeligneRep₂ x.k x.P Ω 2) :
    let ρ := (V.ρ.comp (Subgroup.inclusion (in_weil_group x))).toHomUnits
    let j := V.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)
    Finite ρ.range ∧ IsUnit j ∧
      ∃ (φ : MulAut ρ.range) (W : Subgroup ρ.range) (_ : W.Normal),
        IsPGroup p W ∧ IsCyclic (ρ.range ⧸ W) ∧
        (∀ u, QuotientGroup.mk' W (φ u) =
          (QuotientGroup.mk' W u) ^ (Ideal.absNorm x.v.asIdeal)) ∧
        ∀ u : ρ.range, j * u.val.val = (φ u).val.val * j := by
  intro ρ j
  obtain ⟨N, hN, he⟩ := V.smooth
  have hk (u : J x) (hu : u.val ∈ Gal N) : ρ u = 1 := by
    apply Units.ext
    exact he (Subgroup.inclusion (in_weil_group x) u) u.property hu
  have hi : (Gal N).FiniteIndex := ⟨by
    rw [CharactersWithLocalConditions.Gal, ← N.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'⟩
  have hki : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le
    (show (Gal N).subgroupOf (J x) ≤ ρ.ker from fun {u} hu => hk u hu)
  have hfin : Finite ρ.range :=
    Finite.of_surjective _ (QuotientGroup.quotientKerEquivRange ρ).surjective
  let f : x.W := ⟨F, Subgroup.subset_closure hF⟩
  let b := V.ρ.toHomUnits f
  let v (u : J x) : J x := ⟨_, frob_conj (x := x) hF u⟩
  have hb (u : J x) : ρ (v u) = MulAut.conj b (ρ u) := by
    let w := Subgroup.inclusion (in_weil_group x)
    have hv : w (v u) = f * w u * f⁻¹ := rfl
    change V.ρ.toHomUnits (w (v u)) = b * V.ρ.toHomUnits (w u) * b⁻¹
    rw [hv, map_mul, map_mul, map_inv]
  let a := (MulAut.conj b).toMonoidHom.comp ρ.range.subtype
  let r : ρ.range →* ρ.range := a.codRestrict ρ.range (by
    rintro ⟨_, u, rfl⟩
    exact ⟨v u, hb u⟩)
  have hr : Function.Injective r := by
    intro u u' e
    exact Subtype.ext ((MulAut.conj b).injective (congrArg Subtype.val e))
  let φ : MulAut ρ.range := MulEquiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
  have hφ (u : J x) : ρ.rangeRestrict (v u) = φ (ρ.rangeRestrict u) :=
    Subtype.ext (hb u)
  obtain ⟨W, hn, hw, hc, ht⟩ := tame_quotient x hp hpI F hF
    ρ.rangeRestrict ρ.rangeRestrict_surjective N
    (fun u hu => Subtype.ext (hk u hu)) φ hφ
  refine ⟨hfin, b.isUnit, φ, W, hn, hw, hc, ht, ?_⟩
  intro u
  have hm : b * u.val = (φ u).val * b := by
    change b * u.val = b * u.val * b⁻¹ * b
    rw [inv_mul_cancel_right]
  exact congrArg Units.val hm

/-- All arithmetic Frobenius lifts are in a single inertia coset. -/
theorem frob_ratio {x : Pt} {F H : G} (hF : IsFrob x.k x.P F)
    (hH : IsFrob x.k x.P H) : H * F⁻¹ ∈ J x := by
  refine ⟨Ideal.mem_inertia.mpr ?_, Subgroup.mul_mem _ hH.1 (Subgroup.inv_mem _ hF.1)⟩
  intro z
  have h := x.P.sub_mem (hH.2 (F⁻¹ • z)) (hF.2 (F⁻¹ • z))
  simpa [mul_smul] using h

/-- The Weil group in the upstream definition is generated by Frobenius lifts.
This step avoids making any choice of a splitting of a residue quotient. -/
theorem weil_commute (x : Pt) (F : G) (hF : IsFrob x.k x.P F) {Ω : Type} [Field Ω]
    (V : WeilDeligneRep₂ x.k x.P Ω 2) :
    let ρ := (V.ρ.comp (Subgroup.inclusion (in_weil_group x))).toHomUnits
    let j := V.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)
    IsCyclic ρ.range → (∀ u : ρ.range, j * u.val.val = u.val.val * j) →
      ∀ u v, V.ρ u * V.ρ v = V.ρ v * V.ρ u := by
  intro ρ j hcyc hc
  let f : x.W := ⟨F, Subgroup.subset_closure hF⟩
  let τ := V.ρ.toHomUnits
  let S := insert (τ f) (Set.range ρ.range.subtype)
  have hpair : S.Pairwise Commute := by
    let _ := IsCyclic.commGroup (α := ρ.range)
    rintro a (rfl | ⟨u, rfl⟩) b (rfl | ⟨v, rfl⟩) _
    · exact Commute.refl _
    · exact Units.ext (hc v)
    · exact Units.ext (hc u).symm
    · exact (Commute.all u v).map ρ.range.subtype
  let D := Subgroup.closure S
  have hm : IsMulCommutative D := Subgroup.isMulCommutative_closure hpair
  let K := D.comap τ
  have hg : x.W ≤ K.map x.W.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro H hH
    let w : x.W := ⟨H, Subgroup.subset_closure hH⟩
    refine ⟨w, ?_, rfl⟩
    change τ w ∈ D
    rw [← inv_mul_cancel_right w f, map_mul]
    refine D.mul_mem ?_ (Subgroup.subset_closure (Set.mem_insert _ _))
    let u : J x := ⟨H * F⁻¹, frob_ratio (x := x) hF hH⟩
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨ρ.rangeRestrict u, rfl⟩)
  have ht : (⊤ : Subgroup x.W) ≤ K := Subgroup.map_subtype_le_map_subtype.mp
    ((Subgroup.map_subtype_le _).trans hg)
  intro u v
  have he := isMulCommutative_iff.mp hm ⟨τ u, ht (Subgroup.mem_top u)⟩
    ⟨τ v, ht (Subgroup.mem_top v)⟩
  exact congrArg (fun z : D => z.val.val) he

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.frob_conj
#print axioms NumberFieldES.Ramification.tame_quotient
#print axioms NumberFieldES.Ramification.weil_action
#print axioms NumberFieldES.Ramification.weil_commute