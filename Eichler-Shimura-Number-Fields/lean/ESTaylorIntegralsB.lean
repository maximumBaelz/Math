import ESTaylorAdelic
import ESTaylorHarmonic
/-!
# Taylor's criterion without a cuspidal or residual spectral decomposition

For harmonic coefficient functions we use a statement about the constant
term on principal diagonal translations. Integrating the actual sum over
the local double coset then kills every constant term of a simultaneous
eigenvector failing Taylor's test. No automorphic representation occurs
in these comparison hypotheses.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
open NumberField Filter MeasureTheory
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open AbelianMotives.ClassicalResults₂.WeightOneSystems
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF satI)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric IsEigen HasLevel FiniteLevel generated)
open RamanujanSelberg (Sat G IsCuspForm HasInfinitesimalCharacter KO finitePlaceEmbedding
  blockScalarDiagonal hecke Unif q)
open scoped Classical InnerProductSpace
namespace NumberFieldES.Taylor
open NumberFieldES.Conductor
variable {k : Fld} [NumberField k] {N : Ideal (𝓞 k)} {θ : Operators N → ℂ}
  {φ : G k 2 → ℂ}

open RamanujanSelberg (Ad Blk uni)
abbrev DegreeGL {k : Fld} [NumberField k] (v : Place k) :=
  Matrix.GeneralLinearGroup (Fin 2) (v.adicCompletion k)

abbrev PrimeOrbit {k : Fld} [NumberField k] (v : Place k) (ϖ : (v.adicCompletion k)ˣ) :=
  MulAction.orbit (KO v 2) ((blockScalarDiagonal 1 ϖ : DegreeGL v) : DegreeGL v ⧸ KO v 2)

/-- Numerical degree of the local correspondence. -/
def PrimeDegree (v : Place k) : Prop :=
  ∃ ϖ, Unif v ϖ ∧ (PrimeOrbit v ϖ).Finite ∧ (PrimeOrbit v ϖ).ncard = 1 + Ideal.absNorm v.asIdeal

abbrev Unipotent (k : Fld) [NumberField k] := Blk 2 1 → Ad k

abbrev Cell {k : Fld} [NumberField k] (μ : Measure (Unipotent k)) (E : Set (Unipotent k)) :=
  IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk 2 1 =>
    AdeleRing.principalSubgroup (𝓞 k) k) E μ

def ct (φ : G k 2 → ℂ) (μ : Measure (Unipotent k)) (E : Set (Unipotent k)) (g : G k 2) :=
  ∫ x in E, φ (uni x * g) ∂μ

private theorem orbit_invariant {A H : Type} [Group H] [Group A] (K : Subgroup H)
    (e : H →* A) (f : A → ℂ) (t : H)
    (hK : ∀ a ∈ K, ∀ g, f (g * e a) = f g)
    (ht : ∀ g, f (g * e t) = f g)
    (c : H ⧸ K) (hc : c ∈ MulAction.orbit K (t : H ⧸ K)) (g : A) :
    f (g * e c.out) = f g := by
  obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hc
  change f (g * e (QuotientGroup.mk (a.val*t) : H ⧸ K).out) = f g
  obtain ⟨b,hb⟩ := QuotientGroup.mk_out_eq_mul K (a.val*t)
  rw [hb,map_mul,← mul_assoc,hK _ b.property,map_mul,← mul_assoc,ht,hK _ a.property]

/-- The principal diagonal identity and right invariance imply the same
identity on each branch. The integral of the Hecke sum gives the degree
factor even when the test eigenvalue is zero. -/
theorem constant_zero {v : Place k} (hd : PrimeDegree v) {z : ℂ}
    (he : ∀ ϖ, Unif v ϖ → ∀ g, hecke v (blockScalarDiagonal 1 ϖ) φ g = z * φ g)
    (hn : z ≠ 1 + (Ideal.absNorm v.asIdeal : ℂ))
    (hk : ∀ a ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v a) = φ g)
    {μ : Measure (Unipotent k)} {E : Set (Unipotent k)}
    (hi : ∀ g : G k 2, IntegrableOn (fun x => φ (uni x * g)) E μ)
    (ht : ∀ ϖ, Unif v ϖ → ∀ g, ct φ μ E (g * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) = ct φ μ E g)
    (g : G k 2) : ct φ μ E g = 0 := by
  obtain ⟨ϖ,hu,hfin,hcard⟩ := hd
  have hk' (a) (ha : a ∈ KO v 2) (j : G k 2) :
      ct φ μ E (j * finitePlaceEmbedding v a) = ct φ μ E j := by
    simp only [ct,← mul_assoc,hk a ha]
  let S := PrimeOrbit v ϖ
  let _ : Fintype S := hfin.fintype
  let b := fun c : S => finitePlaceEmbedding v c.val.out
  have hb (c : S) : ct φ μ E (g * b c) = ct φ μ E g :=
    orbit_invariant _ _ (ct φ μ E) _ hk' (ht ϖ hu) _ c.property g
  have hsum (x : Unipotent k) :
      z * φ (uni x * g) = ∑ c : S, φ (uni x * (g * b c)) := by
    rw [← he ϖ hu,hecke,← finsum_set_coe_eq_finsum_mem,finsum_eq_sum_of_fintype]
    simp only [b,mul_assoc]
    rfl
  have hI (c : S) (_ : c ∈ Finset.univ) :
      Integrable (fun x : Unipotent k => φ (uni x * (g * b c))) (μ.restrict E) :=
    hi _
  have heq : z * ct φ μ E g = (1 + (Ideal.absNorm v.asIdeal : ℂ)) * ct φ μ E g := calc
    _ = ∫ x in E, z * φ (uni x * g) ∂μ := (integral_const_mul z _).symm
    _ = ∫ x in E, ∑ c : S, φ (uni x * (g * b c)) ∂μ := by simp_rw [hsum]
    _ = ∑ c : S, ct φ μ E (g * b c) := integral_finsetSum _ hI
    _ = _ := by
      have hc : Fintype.card S = 1 + Ideal.absNorm v.asIdeal :=
        Nat.card_eq_fintype_card.symm.trans hcard
      simp only [hb,Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  by_contra h
  exact hn (mul_right_cancel₀ h heq)

/-- Regularity, invariance and constant-term input for a scalar
coefficient of a harmonic form. No Hecke eigenfunction is posited. -/
structure CoefficientLaws (N : Ideal (𝓞 k)) (φ : G k 2 → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : Matrix.GeneralLinearGroup (Fin 2) k) g,
    φ (Matrix.GeneralLinearGroup.map (algebraMap k (Ad k)) γ * g) = φ g
  cen : ∀ z : (Ad k)ˣ, ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal 2 z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  finite : FiniteLevel φ
  level : ∀ v : Place k, HasLevel v (multiplicity v.asIdeal N) φ
  infinity : ∀ τ : k →+* ℂ, HasInfinitesimalCharacter τ φ infinityTwo
  constant : ∀ (μ : Measure (Unipotent k)) [μ.IsAddHaarMeasure] E, Cell μ E →
    (∀ g : G k 2, IntegrableOn (fun x => φ (uni x * g)) E μ) ∧
    ∀ (v : Good N), ray N v.val.asIdeal = ray N 1 → ∀ ϖ, Unif v.val ϖ →
    ∀ g, ct φ μ E (g * finitePlaceEmbedding v.val (blockScalarDiagonal 1 ϖ)) = ct φ μ E g

variable {p : Good N} {w : 𝓞 k}

theorem CoefficientLaws.cusp (h : CoefficientLaws N φ) (hφ : φ ≠ 0)
    (hw : RayGenerator p w) (hd : PrimeDegree p.val) {z s : ℂ}
    (ht : ∀ ϖ, Unif p.val ϖ → ∀ g, hecke p.val (blockScalarDiagonal 1 ϖ) φ g = z * φ g)
    (hs : ∀ ϖ, Unif p.val ϖ → ∀ g, hecke p.val (blockScalarDiagonal 2 ϖ) φ g = s * φ g)
    (hn : z ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    IsCuspForm φ := by
  have hl := h.level p.val
  rw [multiplicity_eq_zero_of_not_dvd p.property] at hl
  obtain ⟨a,ha,_⟩ := sat_of_generators p.val hl _ _ ht hs
  refine ⟨h.cont,h.inv,h.cen,h.bdd,?_,hφ⟩
  intro i hi hi'
  have hi1 : i = 1 := by omega
  subst i
  intro μ inst E hE g
  obtain ⟨hint,hct⟩ := h.constant μ E hE
  exact constant_zero hd ht hn ha.2.1 hint (hct p hw.ray_one) g

variable {Z D : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  [AddCommGroup D] [Module ℂ D]

/-- Harmonic forms have separating scalar components, for example after
taking components in a frame and projecting along central characters.
The two intertwinings are equalities of operators before diagonalization. -/
structure CoefficientModel (F : ClosedForms (Operators N) Z D) (A : Type) where
  coeff : A → Z →ₗ[ℂ] (G k 2 → ℂ)
  separate : ∀ y ∈ F.cobᗮ, (∀ i, coeff i y = 0) → y = 0
  laws : ∀ i, ∀ y ∈ F.cobᗮ, CoefficientLaws N (coeff i y)
  T : ∀ i, ∀ y ∈ F.cobᗮ, ∀ (v : Good N) ϖ, Unif v.val ϖ → ∀ g,
    hecke v.val (blockScalarDiagonal 1 ϖ) (coeff i y) g = coeff i (F.hecke (.inl v) y) g
  S : ∀ i, ∀ y ∈ F.cobᗮ, ∀ (v : Good N) ϖ, Unif v.val ϖ → ∀ g,
    hecke v.val (blockScalarDiagonal 2 ϖ) (coeff i y) g = coeff i (F.hecke (.inr v) y) g

/-- Neither a list of cuspidal representations, an expansion in
eigenvectors nor a residual quotient occurs in the hypotheses. -/
theorem cusp_from_integrals {A B : Type} {W : B → Type}
    [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
    (F : ClosedForms (Operators N) Z D) (r : F.StarRelations)
    (R : Restriction F.comparison W p w) (hw : RayGenerator p w)
    (hd : PrimeDegree p.val) (M : CoefficientModel F A)
    {x : Module.Dual ℂ D} (hx : x ≠ 0)
    (he : ∀ i, (F.transpose i).dualMap x = θ i • x)
    (hn : θ (.inl p) ≠ 1 + (Ideal.absNorm p.val.asIdeal : ℂ)) :
    ∃ σ : CF k, Matches N θ σ := by
  obtain ⟨y,hy,hy0,_,hθ⟩ := F.harmonic_eigenvector r R hw hx he hn
  obtain ⟨i,hi⟩ := not_forall.mp (mt (M.separate y hy) hy0)
  have ht (v : Good N) (ϖ) (hu : Unif v.val ϖ) (g : G k 2) :
      hecke v.val (blockScalarDiagonal 1 ϖ) (M.coeff i y) g = θ (.inl v) * M.coeff i y g := by
    rw [M.T i y hy v ϖ hu,hθ,map_smul,Pi.smul_apply,smul_eq_mul]
  have hs (v : Good N) (ϖ) (hu : Unif v.val ϖ) (g : G k 2) :
      hecke v.val (blockScalarDiagonal 2 ϖ) (M.coeff i y) g = θ (.inr v) * M.coeff i y g := by
    rw [M.S i y hy v ϖ hu,hθ,map_smul,Pi.smul_apply,smul_eq_mul]
  have h := M.laws i y hy
  have hc := h.cusp hi hw hd (ht p) (hs p) hn
  exact cusp_of_adelic (level_ne_zero p) hc h.finite h.level h.infinity ht hs
end NumberFieldES.Taylor
#print axioms NumberFieldES.Taylor.constant_zero
#print axioms NumberFieldES.Taylor.CoefficientLaws.cusp
#print axioms NumberFieldES.Taylor.cusp_from_integrals
