import ESTaylorCosets

/-!
# Boundary filtration and determinant action

The classical inputs here are subquotients of the unit-group cohomology
on the E₂ page, the edge map, exactness of restriction and the geometric
pullbacks by representatives of the correspondence. On the residual side
only the determinant action on narrow ray classes is used. The two scalar
actions at the principal prime are conclusions of the calculation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open NumberField
open MainClauses.AbelianCuspForms hiding Rep
open MainClauses.ArithmeticGeometry.AbelianModularity
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open scoped Classical
namespace NumberFieldES.Taylor

section UnitFiltration
variable {k : Fld} [NumberField k]

/-- The exterior basis vector indexed by S transforms through the product
of its embeddings under the diagonal units. -/
def weightRep (U : Subgroup (𝓞 k)ˣ) (S : Finset (k →+* ℂ)) : Rep.{0} ℂ U :=
  Rep.of (X := ℂ) {
    toFun := fun u => (∏ σ ∈ S, σ (u.val : k)) • (1 : Module.End ℂ ℂ)
    map_one' := by
      change (∏ σ ∈ S, σ (1 : k)) • (1 : Module.End ℂ ℂ) = 1
      simp
    map_mul' := by
      intro a b
      change (∏ σ ∈ S, σ ((a.val : k) * (b.val : k))) • (1 : Module.End ℂ ℂ) = _
      simp only [map_mul, Finset.prod_mul_distrib]
      ext
      simp [mul_comm] }

abbrev Weights (k : Fld) [NumberField k] (j : ℕ) :=
  {S : Finset (k →+* ℂ) // S.card + j = Module.finrank ℚ k}

abbrev UnitPage (U : Subgroup (𝓞 k)ˣ) (j : ℕ) :=
  (S : Weights k j) → ↥(groupCohomology (weightRep U S.val) j)

theorem unitPage_zero (U : Subgroup (𝓞 k)ˣ) [U.FiniteIndex]
    (j : ℕ) (hj : 0 < j) (hb : j ≤ NumberField.Units.rank k)
    (z : UnitPage U j) : z = 0 := by
  funext S
  change z S = 0
  by_contra hn
  have hs : S.val = Finset.univ := by
    refine top_weight U S.val j S.property hb ?_
    intro u hu
    exact scalar_of_cohomology (⟨u,hu⟩ : U) _ (fun _ => rfl) hn
  have ht := S.property
  rw [hs, Finset.card_univ, Embeddings.card] at ht
  omega

variable {W : Type} [AddCommGroup W] [Module ℂ W]
/-- The surviving graded piece of a decreasing filtration. -/
abbrev Piece (F : ℕ → Submodule ℂ W) (j : ℕ) :=
  (F j) ⧸ ((F (j+1)).comap (F j).subtype)

/-- A piece is allowed to be an arbitrary subquotient of its E₂ term.
No degeneration or splitting of the boundary spectral sequence is required. -/
def SubquotientOf (X Y : Type) [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] : Prop :=
  ∃ U : Submodule ℂ Y, ∃ f : U →ₗ[ℂ] X, Function.Surjective f

theorem SubquotientOf.zero {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (h : SubquotientOf X Y)
    (hz : ∀ y : Y, y = 0) (x : X) : x = 0 := by
  obtain ⟨U,f,hf⟩ := h
  obtain ⟨y,rfl⟩ := hf x
  have hy : y = 0 := Subtype.ext (hz y.val)
  rw [hy,map_zero]

/-- The exact spectral input at a boundary component. F¹ is the kernel of
the edge map into the cohomology of the unipotent radical. -/
structure Edge (k : Fld) [NumberField k] (W : Type) [AddCommGroup W] [Module ℂ W] where
  U : Subgroup (𝓞 k)ˣ
  finiteIndex : U.FiniteIndex
  F : ℕ → Submodule ℂ W
  decreasing : Antitone F
  separated : F (NumberField.Units.rank k + 1) = ⊥
  pieces : ∀ j, 0 < j → j ≤ NumberField.Units.rank k →
    SubquotientOf (Piece F j) (UnitPage U j)
  form : W →ₗ[ℂ] TopForm k
  kernel : LinearMap.ker form = F 1

theorem Edge.injective (E : Edge k W) : Function.Injective E.form := by
  let _ := E.finiteIndex
  rw [← LinearMap.ker_eq_bot, E.kernel, eq_bot_iff]
  intro x hx
  have step (i : ℕ) (hi : i ≤ NumberField.Units.rank k) : x ∈ E.F (i+1) := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      have hy := ih (by omega)
      have hz := (E.pieces (i+1) (by omega) hi).zero
        (unitPage_zero _ _ (by omega) hi) (Submodule.Quotient.mk (⟨x,hy⟩ : E.F (i+1)))
      exact (Submodule.Quotient.mk_eq_zero
        ((E.F (i+1+1)).comap (E.F (i+1)).subtype)).mp hz
  have h := step _ le_rfl
  rw [E.separated] at h
  exact h
end UnitFiltration

section BoundaryEdge
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}
  {H C L D B : Type} [AddCommGroup H] [Module ℂ H]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup L] [Module ℂ L]
  {A : Comparison (Operators N) H C L D}
  {W : B → Type} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]

/-- Geometric input. The boundary exact sequence, the edge maps at the
cusps, and functoriality of restriction for a sum of upper triangular
correspondences. No Hecke scalars and no splitting are supplied. -/
structure Restriction (A : Comparison (Operators N) H C L D)
    (W : B → Type) [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
    (p : Good N) (w : 𝓞 k) where
  edge : ∀ b, Edge k (W b)
  res : H →ₗ[ℂ] (∀ b, W b)
  exactness : Function.Exact A.forget res
  denominator : B → 𝓞 k
  away : ∀ b, denominator b ∉ p.val.asIdeal
  pullback :
    let _ : Fintype (Residue p) := Fintype.ofFinite _
    ∀ b M, Chart p w (denominator b) M → ∀ x v,
      (edge b).form (res (A.ordinary (.inl p) x) b) v =
        ∑ i, (edge b).form (res x b) (fun j => conjugateRadical (M i) (v j))

theorem Restriction.action (G : Restriction A W p w) (hw : RayGenerator p w) (x : H) :
    G.res (A.ordinary (.inl p) x) = (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • G.res x := by
  funext b
  apply (G.edge b).injective
  rw [Pi.smul_apply, map_smul]
  obtain ⟨l,hl⟩ := hw.chart (G.denominator b) (G.away b)
  apply AlternatingMap.ext
  intro v
  rw [AlternatingMap.smul_apply, smul_eq_mul]
  exact (G.pullback b _ hl x v).trans (hw.top_trace l _ v)

theorem Restriction.compact_lift (G : Restriction A W p w) (hw : RayGenerator p w)
    {x : H} {t : ℂ} (he : A.ordinary (.inl p) x = t • x)
    (hn : t ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ c, A.forget c = x := by
  apply (G.exactness x).mp
  have h := G.action hw x
  rw [he, map_smul] at h
  by_contra hx
  exact hn (smul_left_injective ℂ hx h)

end BoundaryEdge

section RayAction
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k}

/-- The integral ray relation, with the real places included. Only
classes represented by ideals prime to N will be evaluated. -/
def RayRelation (N : Ideal (𝓞 k)) (I J : Ideal (𝓞 k)) : Prop :=
  ∃ a b : 𝓞 k, a ≠ 0 ∧ b ≠ 0 ∧
    IsUnit (Ideal.Quotient.mk N a) ∧ Ideal.Quotient.mk N a = Ideal.Quotient.mk N b ∧
    (∀ f : k →+* ℝ, 0 < f (a : k) * f (b : k)) ∧
    Ideal.span {a} * I = Ideal.span {b} * J

abbrev RayClasses (N : Ideal (𝓞 k)) := Quot (RayRelation N)
def ray (N : Ideal (𝓞 k)) : Ideal (𝓞 k) → RayClasses N := Quot.mk _

omit [NumberField ↥k] in
theorem RayGenerator.ray_one (hw : RayGenerator p w) :
    ray N p.val.asIdeal = ray N 1 := by
  apply Quot.sound
  refine ⟨1,w,one_ne_zero,fun h => hw.nonzero (by rw [h]; rfl),?_,?_,?_,?_⟩
  · rw [map_one]; exact isUnit_one
  · exact (Ideal.Quotient.eq.mpr hw.congruent).symm
  · intro f
    change 0 < f 1 * f (w : k)
    rw [map_one, one_mul]
    exact hw.positive f
  · rw [Ideal.span_singleton_one, Ideal.top_mul, mul_one, hw.generates]

variable {J H C L D V R : Type}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup L] [Module ℂ L] [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
  {a : J → Operators N → ℂ} {A : Comparison (Operators N) H C L D}
  {S : Spectrum A J V R a}

/-- The residual component consists of determinant functions modulo the
ray relation. This is an input about the shape of the residual spectrum.
Each summand uses the determinant of the actual representative. -/
structure DeterminantPart (S : Spectrum A J V R a)
    (p : Good N) (w : 𝓞 k) where
  translate : RayClasses N → Module.End ℂ R
  unit : translate (ray N 1) = 1
  trace :
    let _ : Fintype (Residue p) := Fintype.ofFinite _
    ∀ M, Chart p w 1 M → ∀ y, S.res (A.harmonic (.inl p) y) =
      ∑ i, translate (ray N (Ideal.span {(M i).det})) (S.res y)

theorem DeterminantPart.scalar (T : DeterminantPart S p w) (hw : RayGenerator p w) (y : L) :
    S.res (A.harmonic (.inl p) y) =
      (1 + (Ideal.absNorm p.val.asIdeal : ℂ)) • S.res y := by
  let _ : Fintype (Residue p) := Fintype.ofFinite _
  have hc : Fintype.card (Residue p) = Ideal.absNorm p.val.asIdeal :=
    Nat.card_eq_fintype_card.symm
  obtain ⟨l,hl⟩ := hw.chart 1 ((Ideal.ne_top_iff_one _).mp p.val.isMaximal.ne_top)
  rw [T.trace _ hl y, Fintype.sum_option, add_smul, one_smul, Nat.cast_smul_eq_nsmul]
  simp only [hl.det, ← hw.generates, hw.ray_one, T.unit, Module.End.one_apply,
    Finset.sum_const, Finset.card_univ, hc]
end RayAction

section Eigensystems
variable {k : Fld} [NumberField k]
variable {J H C L D B V R : Type} [Fintype J]
  [AddCommGroup H] [Module ℂ H] [AddCommGroup C] [Module ℂ C] [AddCommGroup L] [Module ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup R] [Module ℂ R]
  {N : Ideal (𝓞 k)} {p : Good N} {w : 𝓞 k} {π : J → CF k}
  {A : Comparison (Operators N) H C L D}
  {W : B → Type} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]

theorem cusp_from_filtration (hw : RayGenerator p w)
    (G : Restriction A W p w)
    (S : Spectrum A J V R (fun j => eigenvalues N (π j))) (T : DeterminantPart S p w)
    (spec : ∀ j, (π j).rk = 2 ∧ AutomorphicRepresentationsGL.Cen (π j).f.1 0 ∧
      (π j).f.Wt (fun _ _ => 0) ∧ ∀ v : Place k, LocalVector (π j) v (multiplicity v.asIdeal N))
    {θ : Operators N → ℂ} {x : H} (hx : x ≠ 0) (he : ∀ i, A.ordinary i x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ := by
  have dict : MainClauses.ArithmeticGeometry.Dict.OverField k := Results.words.2.2.2.2.2.2.2.2.1.2 k
  obtain ⟨c,hc⟩ := G.compact_lift hw (he (.inl p)) hn
  obtain ⟨j,hj⟩ := cusp_transfer A θ (fun j => eigenvalues N (π j)) (.inl p) _ S
    (T.scalar hw) hn (c := c) (by rwa [hc]) (by rw [hc]; exact he)
  have hd := cuspData_of_vectors dict (spec j).1 (spec j).2.1 (spec j).2.2.1 (spec j).2.2.2
  refine ⟨π j, parallel_of_trivial hd.rank hd.center hd.trivialWeight, ?_, ?_⟩
  · intro v
    exact ⟨hj (.inl v), hj (.inr v)⟩
  · exact conductor_le hd.newvectors _ hd.vectors
end Eigensystems
end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.Edge.injective
#print axioms NumberFieldES.Taylor.Restriction.action
#print axioms NumberFieldES.Taylor.Restriction.compact_lift
#print axioms NumberFieldES.Taylor.DeterminantPart.scalar
#print axioms NumberFieldES.Taylor.cusp_from_filtration

