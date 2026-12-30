import LieActionB
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical
open TrivSqZeroExt
namespace NumberFieldES.Lie
variable (L : Subfield ℂ)

/-- Keep the infinitesimal coefficients over ℂ, but use L for the residue. -/
def jets : Subring (DualNumber ℂ) :=
  L.toSubring.comap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

abbrev S (R : Type) [CommRing R] := Spec (.of R)

def rev {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : S B ⟶ S A :=
  Spec.map (CommRingCat.ofHom f)

theorem rev_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) : rev g ≫ rev f = rev (g.comp f) := by
  simp only [rev, CommRingCat.ofHom_comp, Spec.map_comp]

theorem rev_inj {A B : Type} [CommRing A] [CommRing B] :
    Function.Injective (@rev A B _ _) := fun _ _ h => congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem one_point {R : Type} [CommRing R] (h : ∀ x : R, x * x = 0 ∨ IsUnit x) :
    Subsingleton (S R) := by
  change Subsingleton (PrimeSpectrum R)
  have hiff (p : PrimeSpectrum R) (x : R) : x ∈ p.asIdeal ↔ x*x = 0 := by
    constructor
    · intro hx
      exact (h x).resolve_right fun hu => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hx hu)
    · intro hx
      exact p.isPrime.mem_of_pow_mem 2 (by rw [pow_two, hx]; exact p.asIdeal.zero_mem)
  constructor
  intro p q
  apply PrimeSpectrum.ext
  ext x
  rw [hiff, hiff]

theorem dual_sub : Subsingleton (S (DualNumber ℂ)) := by
  apply one_point
  intro x
  by_cases h : x.fst = 0
  · left
    apply TrivSqZeroExt.ext <;> simp [h]
  · right
    exact isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

theorem jets_sub : Subsingleton (S (jets L)) := by
  apply one_point
  intro x
  by_cases h : x.val.fst = 0
  · left
    apply Subtype.ext
    change x.val * x.val = 0
    apply TrivSqZeroExt.ext <;> simp [h]
  · right
    let y : jets L := ⟨x.val⁻¹, by
      change (x.val⁻¹).fst ∈ L
      rw [fst_inv]
      exact L.inv_mem x.property⟩
    exact ⟨⟨x, y, Subtype.ext (TrivSqZeroExt.mul_inv_cancel h),
      Subtype.ext (TrivSqZeroExt.inv_mul_cancel h)⟩, rfl⟩

def base : S (DualNumber ℂ) ⟶ S (jets L) := rev (jets L).subtype

theorem affine_factor {A : Type} [CommRing A] {X : Scheme}
    (hs : Subsingleton (S A)) (x : S A ⟶ X)
    {R : CommRingCat} (f : Spec R ⟶ X) [IsOpenImmersion f]
    (p : S A) (hp : x p ∈ Set.range f) :
    ∃ r : R →+* A, rev r ≫ f = x := by
  have hh : Set.range x ⊆ Set.range f := by
    rintro _ ⟨q, rfl⟩
    rwa [hs.elim q p]
  exact ⟨(Spec.preimage (IsOpenImmersion.lift f x hh)).hom,
    by rw [show rev (Spec.preimage (IsOpenImmersion.lift f x hh)).hom =
          IsOpenImmersion.lift f x hh from Spec.map_preimage _, IsOpenImmersion.lift_fac]⟩

theorem base_cancel {X : Scheme} {f g : S (jets L) ⟶ X}
    (h : base L ≫ f = base L ≫ g) : f = g := by
  let p : S (DualNumber ℂ) := IsLocalRing.closedPoint (DualNumber ℂ)
  obtain ⟨R, u, hu, z, hz⟩ := Scheme.exists_Spec_apply_eq (f (base L p))
  obtain ⟨a, rfl⟩ := affine_factor (jets_sub L) f u (base L p) ⟨z, hz⟩
  have he : u z = g (base L p) := hz.trans (congrArg (fun a : S (DualNumber ℂ) ⟶ X => a p) h)
  obtain ⟨b, rfl⟩ := affine_factor (jets_sub L) g u (base L p) ⟨z, he⟩
  rw [← Category.assoc, ← Category.assoc, cancel_mono, base, rev_comp, rev_comp] at h
  have ha := rev_inj h
  have hab : a = b := RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun ha x)
  rw [hab]

def reduce : DualNumber ℂ →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom

/-- A dual point reducing to an L-point factors through the intermediate jets. -/
theorem factor {X : Scheme} (f : S (DualNumber ℂ) ⟶ X) (g : S L ⟶ X)
    (h : rev reduce ≫ f = rev L.subtype ≫ g) :
    ∃ a : S (jets L) ⟶ X, base L ≫ a = f := by
  let p : S ℂ := IsLocalRing.closedPoint ℂ
  obtain ⟨R, u, hu, z, hz⟩ := Scheme.exists_Spec_apply_eq (f (rev reduce p))
  obtain ⟨a, rfl⟩ := affine_factor dual_sub f u (rev reduce p) ⟨z, hz⟩
  have he : u z = g (rev L.subtype p) := hz.trans (congrArg (fun a : S ℂ ⟶ X => a p) h)
  obtain ⟨b, rfl⟩ := affine_factor (by change Subsingleton (PrimeSpectrum L); infer_instance)
    g u (rev L.subtype p) ⟨z, he⟩
  rw [← Category.assoc, ← Category.assoc, cancel_mono, rev_comp, rev_comp] at h
  have ha := rev_inj h
  let a' := a.codRestrict (jets L) fun x => by
    change reduce (a x) ∈ L
    rw [show reduce (a x) = ↑(b x) from DFunLike.congr_fun ha x]
    exact (b x).property
  exact ⟨rev a' ≫ u, by rw [← Category.assoc, base, rev_comp]; rfl⟩

end NumberFieldES.Lie
#print axioms NumberFieldES.Lie.factor
