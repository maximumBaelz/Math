import ESTaylorGerms
/-!
# Truncated bar model of one end

The coefficient of unit degree j and radical degree [k:ℚ] - j
is a sum of the embedding characters.  Use the inhomogeneous bar
complex through the rank of the units (good truncation), with the
degree-zero term written as invariant alternating forms.  This file
computes that model. A comparison with geometric cochains is separate.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
open NumberField
open MainClauses.AbelianCuspForms hiding Rep
open MainClauses.ArithmeticGeometry.AbelianModularity
open CharactersWithLocalConditions (Fld)
open scoped Classical
namespace NumberFieldES.Taylor.Ends
variable {k : Fld} [NumberField k]

open CategoryTheory groupCohomology

/-- The differential to cocycles is onto when the cohomology vanishes. -/
theorem primitives {G : Type} [Group G] (A : Rep.{0} ℂ G) (j : ℕ)
    (h : ∀ x : groupCohomology A (j+1), x = 0) :
    Function.Surjective (toCocycles A j (j+1)) := by
  let K := inhomogeneousCochains A
  have hz : Limits.IsZero (K.homology (j+1)) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => (h x).trans (h y).symm⟩
  have he := (K.exactAt_iff_isZero_homology (j+1)).mpr hz
  apply (ModuleCat.epi_iff_surjective _).mp
  have ep := (K.exactAt_iff (j+1) |>.mp he).epi_toCycles
  have hi : (ComplexShape.up ℕ).prev (j+1) = j := by simp
  change Epi (K.toCycles j (j+1))
  have aux (i : ℕ) (ht : (ComplexShape.up ℕ).prev (j+1) = i) :
      Epi (K.toCycles i (j+1)) := by
    subst i
    exact ep
  exact aux j hi

variable (U : Subgroup (𝓞 k)ˣ)

/-- The degree-zero cocycles, i.e. the invariant forms. -/
def fixed : Submodule ℂ (TopForm k) where
  carrier := {a | ∀ (u : U) (x : Fin (Module.finrank ℚ k) → k),
    a (fun i => (u.val : k) * x i) = a x}
  zero_mem' := by intro u x; rfl
  add_mem' := by
    intro a b ha hb u x
    simp only [AlternatingMap.add_apply, ha u x, hb u x]
  smul_mem' := by
    intro c a ha u x
    simp only [AlternatingMap.smul_apply, ha u x]

abbrev High (U : Subgroup (𝓞 k)ˣ) :=
  (j : Fin (NumberField.Units.rank k)) → (S : Weights k (j.val+1)) →
    ↥(cocycles (weightRep U S.val) (j.val+1))

abbrev Lower (U : Subgroup (𝓞 k)ˣ) :=
  (j : Fin (NumberField.Units.rank k)) → (S : Weights k (j.val+1)) →
    ↥((inhomogeneousCochains (weightRep U S.val)).X j.val)

def diff : Lower U →ₗ[ℂ] High U where
  toFun g j S := toCocycles (weightRep U S.val) j.val (j.val+1) (g j S)
  map_add' g h := by funext j S; simp only [Pi.add_apply, map_add]
  map_smul' c g := by funext j S; simp only [RingHom.id_apply, Pi.smul_apply, map_smul]

theorem diff_surjective [U.FiniteIndex] : Function.Surjective (diff U) := by
  intro z
  have one (j : Fin (NumberField.Units.rank k)) (S : Weights k (j.val+1)) :
      ∃ g, toCocycles (weightRep U S.val) j.val (j.val+1) g = z j S := by
    apply primitives _ j.val _ (z j S)
    intro x
    let q : UnitPage U (j.val+1) := Function.update 0 S x
    have hz := congrFun (unitPage_zero U (j.val+1) (by omega) j.isLt q) S
    simpa [q] using hz
  choose g hg using one
  exact ⟨g,funext fun j => funext (hg j)⟩

abbrev Closed (U : Subgroup (𝓞 k)ˣ) := ↥(fixed U) × High U
def coboundary : Lower U →ₗ[ℂ] Closed U := LinearMap.prod 0 (diff U)
def top : Closed U →ₗ[ℂ] (fixed U) := LinearMap.fst ℂ _ _

theorem top_exact [U.FiniteIndex] : Function.Exact (coboundary U) (top U) := by
  rintro ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := diff_surjective U y
    exact ⟨u,Prod.ext (Eq.symm h) rfl⟩
  · rintro ⟨u,hu⟩
    rw [← hu]
    rfl

/-- The filtration by minimum unit degree is first taken on cocycles. -/
def byDegree (j : ℕ) : Submodule ℂ (Closed U) where
  carrier := {z | (0 < j → z.1 = 0) ∧
    ∀ i : Fin (NumberField.Units.rank k), i.val + 1 < j → z.2 i = 0}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    intro z z' hz hz'
    constructor
    · intro h; change z.1 + z'.1 = 0; rw [hz.1 h, hz'.1 h, add_zero]
    · intro i hi; change z.2 i + z'.2 i = 0; rw [hz.2 i hi, hz'.2 i hi, add_zero]
  smul_mem' := by
    intro c z hz
    constructor
    · intro h; change c • z.1 = 0; rw [hz.1 h, smul_zero]
    · intro i hi; change c • z.2 i = 0; rw [hz.2 i hi, smul_zero]

def filtration (j : ℕ) : Submodule ℂ (fixed U) :=
  (byDegree U j).map (top U)

theorem filtration_ne {j : ℕ} (hj : j ≠ 0) : filtration U j = ⊥ := by
  rw [filtration, eq_bot_iff]
  rintro x ⟨y,hy,rfl⟩
  exact hy.1 (by omega)

def edge [U.FiniteIndex] : Edge k (fixed U) where
  U := U
  finiteIndex := inferInstance
  F := filtration U
  decreasing := by
    intro j l hjl
    by_cases h : l = 0
    · have : j = l := by omega
      rw [this]
    · rw [filtration_ne U h]; exact bot_le
  separated := filtration_ne U (by omega)
  pieces := by
    intro j hj hj'
    refine ⟨⊥,0,?_⟩
    intro c
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hx : x = 0 := by
      apply Subtype.ext
      exact (show filtration U j ≤ ⊥ from le_of_eq (filtration_ne U (by omega))) x.property
    exact ⟨0,by rw [hx]; rfl⟩
  form := (fixed U).subtype
  kernel := by rw [filtration_ne U (by omega), Submodule.ker_subtype]

end NumberFieldES.Taylor.Ends
#print axioms NumberFieldES.Taylor.Ends.top_exact