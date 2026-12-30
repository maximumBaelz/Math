import Restrict02
import ESCSASpanB
import ESMultiplicityScalar
import ESDefiniteForm
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms
open NumberField Module
open MainClauses.ArithmeticGeometry.AbelGeometry (Comparison)
open scoped Classical
namespace NumberFieldES.Definite
open NumberFieldES.Lie NumberFieldES.TateAction NumberFieldES.GoodReduction
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {P : Pair k ℂ} {ℓ : ℕ} [Fact ℓ.Prime]
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]

local notation "F" => PadicAlgCl ℓ
local notation "ι" => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)

/-- At a Hamilton embedding, Rosati fixes the centre and hence the pairing
restricts nondegenerately to the chosen central summand. -/
theorem polarized_exact [NumberField P.E] (st : RosatiStatement) (M : RationalModel P D)
    (q : D →+* Quaternion ℝ) (hc : Comparison k) (hi : P.Index 2)
    (hdim : topologicalKrullDim P.A.X.left = (2 * finrank ℚ P.E : ℕ))
    (hall : ∀ l : P.E →+* F, ∃ t : Rep k ℓ 2, Constituent P.A (fun e => l (P.toImageField e)) 2 t)
    (lam : P.E →+* F) :
    ∀ t : Rep k ℓ 2, Constituent P.A (fun e => lam (P.toImageField e)) 2 t →
      ∃ (J : D → D) (_ : RationalForm D J) (A : Block D F J),
        ∀ g : GaloisGroup k, A.Similitude (t g).val (ι (chi ℓ g)) := by
  intro t ht
  obtain ⟨_,hir,T,j,hj,hg,he⟩ := ht
  let : Algebra.IsCentral P.E D := M.central
  have hd : Module.finrank P.E D = 4 := M.relative_rank hi
  let : FiniteDimensional ℚ D := Module.finite_of_finrank_pos (by
    rw [M.rank hi]
    exact Nat.mul_pos (by decide) Module.finrank_pos)
  let : Nonempty (Fin T.N) := Fin.pos_iff_nonempty.mp (by
    rw [tate_dimension hdim T]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) Module.finrank_pos))
  obtain ⟨A,b,J,hA,hb,hn,hσ,⟨B⟩,hadj⟩ := form_of_rosati st M T hc hi
  have hctr := central_of_positive q B.B B.symm B.positive B.invol B.adjoint
  have hjc (e : P.E) := centre_fixed B hctr hd e
  obtain ⟨a,hjA,hcA,hcz⟩ := tate_restrict (t := t) (lam := lam) hc M T j hj hg he A hA
  obtain ⟨ρ,hρ⟩ := schur_repeated t hir a hcA
  have hfirst (d : D) (x) : first (ρ d) x = a d x :=
    funext fun i => funext fun l => (hρ d x i l).symm
  have hspan : Submodule.span F (Set.range ρ) = ⊤ := by
    let : Algebra P.E F := lam.toAlgebra
    refine csa_span (E := P.E) hd ρ ?_
    intro e
    refine multiplicity_scalar _ _ ?_
    intro x i l
    have eq := hρ (algebraMap P.E D e) x i l
    rw [hcz] at eq
    exact eq
  obtain ⟨L,hsk,hnd,had,hsm⟩ := extend_form (L := F) b hb hn
  let X (d : D) := LinearMap.toMatrix' (A d)
  have had' (d : D) (x y) : L ((X d).map ι *ᵥ x) y =
      L x ((X (J d)).map ι *ᵥ y) := by
    refine had (X d) (X (J d)) ?_ x y
    intro u v
    simp only [X,LinearMap.toMatrix'_mulVec,hadj]
  have hrest := restricted_nondeg (lam := lam) hc hdim hall T j hj he L hnd (by
    intro e
    let f : EndZ P := ⟨e.val,e.property.1⟩
    refine ⟨X (M.emb f),?_,?_⟩
    · intro x
      change T.p (.ofAdd (LinearMap.toMatrix' (A (M.emb f)) *ᵥ x)) = T.p (.ofAdd x) ≫ f.val
      rw [LinearMap.toMatrix'_mulVec]
      exact (hA f x).symm
    · intro x y
      rw [had', show M.emb f = algebraMap P.E D (P.toImageField e) from M.ctr e, hjc])
  let C : LinearMap.BilinForm F (Square F) := L.compl₁₂ j j
  have hpair (d x y) : C (first (ρ d) x) y = C x (first (ρ (J d)) y) := by
    change L (j (first (ρ d) x)) (j y) = L (j x) (j (first (ρ (J d)) y))
    rw [hfirst,hfirst,hjA,hjA]
    exact had' d _ _
  have hgal (g : GaloisGroup k) (x y : Square F) :
      C (second (t g).val x) (second (t g).val y) = ι (chi ℓ g) * C x y := by
    change L (j (fun i => (t g).val *ᵥ x i)) (j (fun i => (t g).val *ᵥ y i)) =
      ι (chi ℓ g) * L (j x) (j y)
    rw [hg,hg]
    exact hsm (T.ρ g).val (chi ℓ g) (hσ g) _ _
  obtain ⟨U,hU⟩ := mk_block (J := J) C (fun x y => hsk (j x) (j y)) hrest
    ρ hspan hpair (fun g => (t g).val) (fun g => ι (chi ℓ g)) hgal
  exact ⟨J,B,U,hU⟩

end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.polarized_exact
open NumberField Matrix
open MainClauses.AbelianCuspForms
open MainClauses.ArithmeticGeometry.AbelianModularity
open MainClauses.ArithmeticGeometry.Place
open MainClauses.ArithmeticGeometry.AbelGeometry
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (Rec EpsilonFactorFunction ArtinMapFamily IsLocalLanglandsData)
open NumberFieldES.Upstream (Linked)
namespace NumberFieldES.Definite
variable {k : Fld} [NumberField k] {P : Pair k ℂ} {π : CF k}
    {ℓ : ℕ} [Fact ℓ.Prime] {v : Place k}
    {ψ : Fam k 2} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra P.E D]


/-- The multiplier on the symmetric binary form is exactly the cyclotomic
character. This argument requires no assumption on any local monodromy. -/
theorem polarized_exact_linked (st : RosatiStatement) (M : Lie.RationalModel P D)
    (ll : IsLocalLanglandsData a ε r) (link : Linked ε r P π ψ)
    (hb : Belongs P π) (hi : P.Index 2) (q : D →+* Quaternion ℝ)
    (lam : P.E →+* PadicAlgCl ℓ) :
    ∀ t : Rep k ℓ 2, Constituent P.A (fun e => lam (P.toImageField e)) 2 t →
      ∃ (J : D → D) (_ : RationalForm D J) (A : Block D (PadicAlgCl ℓ) J),
        ∀ g : GaloisGroup k,
          A.Similitude (t g).val (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (chi ℓ g)) := by
  have h := Results.weights_zero_one_iff_abelian_varieties
  let : NumberField P.E := ((h.2.2.2.1 k).1.form P).1
  have hc := (h.2.1 a ε r ll k).1.1
  obtain ⟨w,hw,_⟩ := link.system
  have hm := (((h.2.2.1 k).2.2 w π hw).2.2 P).mpr hb
  have hall (l : P.E →+* PadicAlgCl ℓ) : ∃ u : Rep k ℓ 2,
      Constituent P.A (fun e => l (P.toImageField e)) 2 u := by
    have words := Results.words.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 k
    have hcomp := (Results.galois_to_automorphic a ε r ll k).1.2.1
    obtain ⟨emb, he⟩ := ((((h.2.2.2.1 k).1.part P 2 ℓ hi).2 l).1)
    obtain ⟨m, t, ht, _⟩ := link.compatible words hcomp emb.symm
    have hLam (e : P.A.Centre) : l (P.toImageField e) = emb.symm.symm (P.φ e) := he _
    have ht' : Constituent P.A (fun e => l (P.toImageField e)) m t := by
      rw [funext hLam]
      exact ht
    have heq := ((h.1.2 k).rank P w 2 hm hi ℓ l 2 m t ht').2
    subst m
    exact ⟨t,ht'⟩
  obtain ⟨t,ht⟩ := hall lam
  have hw2 := ((h.1.2 k).rank P w 2 hm hi ℓ lam 2 2 t ht).1
  obtain ⟨_,g,hg,hd⟩ := (h.1.2 k).dimension P w 2 hm hi
  have hdim : topologicalKrullDim P.A.X.left = (2 * Module.finrank ℚ P.E : ℕ) := by
    rw [←hw2,Nat.mul_assoc] at hd
    rw [hg,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hd]
  exact polarized_exact (k := k) st M q hc hi hdim hall lam
end NumberFieldES.Definite
#print axioms NumberFieldES.Definite.polarized_exact_linked
