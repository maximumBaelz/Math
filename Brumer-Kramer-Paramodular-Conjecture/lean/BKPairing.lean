import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

/-!
# The sign of a pairing on a multiplicity-two constituent

Fix a family of linear operators and a scalar multiplier. For a Galois representation
one uses the operators of the representation and the cyclotomic multiplier.
On two identical copies, an alternating form is determined by two alternating
diagonal blocks and one arbitrary bilinear off-diagonal block. The decomposition
respects the given multiplier, even in characteristic two.
-/

noncomputable section
namespace BKPairing

open Module

variable {K G U : Type*} [Field K] [AddCommGroup U] [Module K U]
variable (ρ : G → Module.End K U) (χ : G → K)

/-- Bilinear pairings of multiplier χ. -/
def pairings : Submodule K (U →ₗ[K] U →ₗ[K] K) where
  carrier := {B | ∀ (g : G) (x y : U), B (ρ g x) (ρ g y) = χ g * B x y}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB g x y
    simp only [LinearMap.add_apply, hA g x y, hB g x y, mul_add]
  smul_mem' := by
    intro a A hA g x y
    simp only [LinearMap.smul_apply, smul_eq_mul, hA g x y, mul_left_comm a (χ g)]

/-- Alternating bilinear pairings of multiplier χ. -/
def alternating : Submodule K (U →ₗ[K] U →ₗ[K] K) where
  carrier := {B | B ∈ pairings ρ χ ∧ LinearMap.IsAlt B}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' := by
    rintro A B ⟨hA,hA'⟩ ⟨hB,hB'⟩
    exact ⟨Submodule.add_mem _ hA hB, fun x => by
      simp only [LinearMap.add_apply, hA' x, hB' x, add_zero]⟩
  smul_mem' := by
    rintro a A ⟨hA,hA'⟩
    exact ⟨Submodule.smul_mem _ a hA, fun x => by
      simp only [LinearMap.smul_apply, hA' x, smul_zero]⟩

theorem alternating_le : alternating ρ χ ≤ pairings ρ χ := fun _ h => h.1

/-- The diagonal action on the sum of two copies. -/
def twice (g : G) : Module.End K (U × U) := (ρ g).prodMap (ρ g)

private def diagL (F : alternating (twice ρ) χ) : alternating ρ χ :=
  ⟨F.val.compl₁₂ (LinearMap.inl K U U) (LinearMap.inl K U U), by
    refine ⟨?_, fun x => F.property.2 (x,0)⟩
    intro g x y
    simpa only [LinearMap.compl₁₂_apply, LinearMap.inl_apply, twice, LinearMap.prodMap_apply,
      map_zero] using F.property.1 g (x,0) (y,0)⟩

private def diagR (F : alternating (twice ρ) χ) : alternating ρ χ :=
  ⟨F.val.compl₁₂ (LinearMap.inr K U U) (LinearMap.inr K U U), by
    refine ⟨?_, fun x => F.property.2 (0,x)⟩
    intro g x y
    simpa only [LinearMap.compl₁₂_apply, LinearMap.inr_apply, twice, LinearMap.prodMap_apply,
      map_zero] using F.property.1 g (0,x) (0,y)⟩

private def offDiag (F : alternating (twice ρ) χ) : pairings ρ χ :=
  ⟨F.val.compl₁₂ (LinearMap.inl K U U) (LinearMap.inr K U U), by
    intro g x y
    simpa only [LinearMap.compl₁₂_apply, LinearMap.inl_apply, LinearMap.inr_apply, twice,
      LinearMap.prodMap_apply, map_zero] using F.property.1 g (x,0) (0,y)⟩

private def glue (A B : alternating ρ χ) (C : pairings ρ χ) : alternating (twice ρ) χ :=
  let l := LinearMap.fst K U U
  let r := LinearMap.snd K U U
  ⟨A.val.compl₁₂ l l + B.val.compl₁₂ r r + C.val.compl₁₂ l r - C.val.flip.compl₁₂ r l, by
    constructor
    · intro g x y
      change A.val (ρ g x.1) (ρ g y.1) + B.val (ρ g x.2) (ρ g y.2) +
        C.val (ρ g x.1) (ρ g y.2) - C.val (ρ g y.1) (ρ g x.2) =
        χ g * (A.val x.1 y.1 + B.val x.2 y.2 + C.val x.1 y.2 - C.val y.1 x.2)
      rw [A.property.1 g, B.property.1 g, C.property g, C.property g, mul_sub, mul_add, mul_add]
    · intro x
      change A.val x.1 x.1 + B.val x.2 x.2 + C.val x.1 x.2 - C.val x.1 x.2 = 0
      rw [A.property.2 x.1, B.property.2 x.2, zero_add, zero_add, sub_self]⟩

/-- Restriction to the two diagonal blocks and the upper-right block. -/
def blockEquiv : alternating (twice ρ) χ ≃ₗ[K]
    (alternating ρ χ × alternating ρ χ) × pairings ρ χ where
  toFun F := ((diagL ρ χ F, diagR ρ χ F), offDiag ρ χ F)
  invFun t := glue ρ χ t.1.1 t.1.2 t.2
  map_add' F H := rfl
  map_smul' a F := rfl
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext₂
    intro x y
    change F.val (x.1,0) (y.1,0) + F.val (0,x.2) (0,y.2) +
      F.val (x.1,0) (0,y.2) - F.val (y.1,0) (0,x.2) = F.val x y
    have ex : (x.1,(0 : U)) + (0,x.2) = x := by simp
    have ey : (y.1,(0 : U)) + (0,y.2) = y := by simp
    rw [sub_eq_add_neg, LinearMap.IsAlt.neg F.property.2 (y.1,0) (0,x.2)]
    conv_rhs =>
      rw [← ex, ← ey]
      simp only [map_add, LinearMap.add_apply]
    abel
  right_inv t := by
    rcases t with ⟨⟨A,B⟩,C⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> apply Subtype.ext <;> apply LinearMap.ext₂ <;>
      intro x y
    · change A.val x y + B.val 0 0 + C.val x 0 - C.val y 0 = A.val x y
      simp
    · change A.val 0 0 + B.val x y + C.val 0 y - C.val 0 x = B.val x y
      simp
    · change A.val x 0 + B.val 0 y + C.val x y - C.val 0 0 = C.val x y
      simp

section
variable {k M N : Type*} [Field k] [AddCommMonoid M] [Module k M] [Module.Finite k M]
  [AddCommMonoid N] [Module k N]

private theorem dimBlocks (A B : Submodule k M) (e : N ≃ₗ[k] (A × A) × B) :
    finrank k N = 2 * finrank k A + finrank k B := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  rw [e.finrank_eq, finrank_prod, finrank_prod, two_mul]

private theorem oneBlocks (A B : Submodule k M)
    (h : 2 * finrank k A + finrank k B = 1) :
    A = ⊥ ∧ finrank k B = 1 := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have h0 : finrank k A = 0 := by omega
  exact ⟨Submodule.finrank_eq_zero.mp h0, by omega⟩

private theorem threeBlocks (A B : Submodule k M) (hle : A ≤ B)
    (h : 2 * finrank k A + finrank k B = 3) (hs : finrank k B ≤ 1) :
    A = B ∧ finrank k A = 1 := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have heq : finrank k A = finrank k B := by omega
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle heq, by omega⟩
end

variable [FiniteDimensional K U]

/-- The dimension identity, with no Schur hypothesis. -/
theorem finrank_twice :
    finrank K (alternating (twice ρ) χ) =
      2 * finrank K (alternating ρ χ) + finrank K (pairings ρ χ) := by
  exact dimBlocks (k := K) (M := U →ₗ[K] U →ₗ[K] K) (N := ↥(alternating (twice ρ) χ))
    (alternating ρ χ) (pairings ρ χ) (blockEquiv ρ χ)

/-- One alternating line on the doubled representation excludes any alternating
form of the same multiplier on the constituent. -/
theorem obstruction (h : finrank K (alternating (twice ρ) χ) = 1) :
    alternating ρ χ = ⊥ ∧ finrank K (pairings ρ χ) = 1 := by
  rw [finrank_twice] at h
  exact oneBlocks (k := K) (M := U →ₗ[K] U →ₗ[K] K) (alternating ρ χ) (pairings ρ χ) h

/-- With the Schur bound, three independent alternating pairings on the doubled
representation force a unique line of pairings on the constituent, all alternating. -/
theorem symplectic_line (h : finrank K (alternating (twice ρ) χ) = 3)
    (hSchur : finrank K (pairings ρ χ) ≤ 1) :
    alternating ρ χ = pairings ρ χ ∧ finrank K (alternating ρ χ) = 1 := by
  rw [finrank_twice] at h
  exact threeBlocks (k := K) (M := U →ₗ[K] U →ₗ[K] K)
    (alternating ρ χ) (pairings ρ χ) (alternating_le ρ χ) h hSchur

/-- The same one-dimensional hypothesis forces symmetry of every pairing on U. -/
theorem orthogonal (h : finrank K (alternating (twice ρ) χ) = 1)
    {B : U →ₗ[K] U →ₗ[K] K} (hB : B ∈ pairings ρ χ) : LinearMap.IsSymm B := by
  have ha : B - B.flip ∈ alternating ρ χ := by
    constructor
    · intro g x y
      change B (ρ g x) (ρ g y) - B (ρ g y) (ρ g x) = χ g * (B x y - B y x)
      rw [hB g, hB g, mul_sub]
    · exact fun x => sub_self (B x x)
  rw [(obstruction ρ χ h).1, Submodule.mem_bot] at ha
  constructor
  intro x y
  have hb := LinearMap.congr_fun (LinearMap.congr_fun ha x) y
  change B x y - B y x = 0 at hb
  exact sub_eq_zero.mp hb

/-- Three dimensions and the Schur bound give an actual nonzero alternating form. -/
theorem exists_alternating (h : finrank K (alternating (twice ρ) χ) = 3)
    (hSchur : finrank K (pairings ρ χ) ≤ 1) :
    ∃ B ∈ pairings ρ χ, LinearMap.IsAlt B ∧ B ≠ 0 := by
  have hne : alternating ρ χ ≠ ⊥ := by
    intro he
    have h1 := (symplectic_line ρ χ h hSchur).2
    rw [he, finrank_bot] at h1
    exact Nat.zero_ne_one h1
  obtain ⟨B, hB, hn⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨B,hB.1,hB.2,hn⟩

section
variable {k M : Type*} [Field k] [AddCommMonoid M] [Module k M]

private theorem lineSpans (A : Submodule k M) (hA : finrank k A = 1)
    {v : M} (hv : v ∈ A) (hn : v ≠ 0) {w : M} (hw : w ∈ A) :
    ∃ c : k, c • v = w := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  have hn' : (⟨v,hv⟩ : A) ≠ 0 := fun hz => hn (congrArg Subtype.val hz)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) _ hn').mp hA ⟨w,hw⟩
  exact ⟨c, congrArg Subtype.val hc⟩
end

omit [FiniteDimensional K U] in
/-- A perfect pairing on the doubled representation rules out a radical on the
unique pairing line of the constituent. This does not require irreducibility. -/
theorem nondegenerate_of_polarization (hd : finrank K (pairings ρ χ) = 1)
    (F : alternating (twice ρ) χ) (hF : LinearMap.Nondegenerate F.val)
    {B : U →ₗ[K] U →ₗ[K] K} (hB : B ∈ pairings ρ χ) (hne : B ≠ 0) :
    LinearMap.Nondegenerate B := by
  have hA : (diagL ρ χ F).val ∈ pairings ρ χ := (diagL ρ χ F).property.1
  obtain ⟨a,ha⟩ := lineSpans (pairings ρ χ) hd hB hne hA
  obtain ⟨c,hc⟩ := lineSpans (pairings ρ χ) hd hB hne (offDiag ρ χ F).property
  have split (x : U) (y : U × U) :
      F.val (x,0) y = a * B x y.1 + c * B x y.2 := by
    have hy : (y.1,(0 : U)) + (0,y.2) = y := by simp
    calc
      _ = F.val (x,0) (y.1,0) + F.val (x,0) (0,y.2) := by rw [← map_add, hy]
      _ = _ := by
        change (diagL ρ χ F).val x y.1 + (offDiag ρ χ F).val x y.2 = _
        rw [← ha, ← hc]
        rfl
  have hleft : LinearMap.SeparatingLeft B := by
    intro x hx
    have hz := hF.1 (x,0) (fun y => by rw [split, hx, hx, mul_zero, mul_zero, add_zero])
    exact congrArg Prod.fst hz
  have hf : B.flip ∈ pairings ρ χ := fun g x y => hB g y x
  obtain ⟨r,hr⟩ := lineSpans (pairings ρ χ) hd hf (fun h => hne (by
    apply LinearMap.ext₂
    intro x y
    exact LinearMap.congr_fun (LinearMap.congr_fun h y) x)) hB
  refine ⟨hleft, fun x hx => hleft x ?_⟩
  intro y
  calc
    B x y = (r • B.flip) x y := by rw [hr]
    _ = 0 := by simp only [LinearMap.smul_apply, LinearMap.flip_apply, hx y, smul_zero]

/-- In the three-dimensional case, a polarization upstairs yields a genuine
symplectic pairing of multiplier χ on one copy. -/
theorem exists_symplectic (h : finrank K (alternating (twice ρ) χ) = 3)
    (hSchur : finrank K (pairings ρ χ) ≤ 1)
    (F : alternating (twice ρ) χ) (hF : LinearMap.Nondegenerate F.val) :
    ∃ B ∈ pairings ρ χ, LinearMap.IsAlt B ∧ LinearMap.Nondegenerate B ∧ B ≠ 0 := by
  obtain ⟨B,hB,ha,hn⟩ := exists_alternating ρ χ h hSchur
  obtain ⟨he,hd⟩ := symplectic_line ρ χ h hSchur
  rw [he] at hd
  exact ⟨B,hB,ha,nondegenerate_of_polarization ρ χ hd F hF hB hn,hn⟩

/-- The corresponding orthogonal conclusion in the one-dimensional case. -/
theorem exists_orthogonal (h : finrank K (alternating (twice ρ) χ) = 1)
    (F : alternating (twice ρ) χ) (hF : LinearMap.Nondegenerate F.val) :
    ∃ B ∈ pairings ρ χ, LinearMap.IsSymm B ∧ LinearMap.Nondegenerate B ∧ B ≠ 0 := by
  have hd := (obstruction ρ χ h).2
  have hne : pairings ρ χ ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hd
    exact Nat.zero_ne_one hd
  obtain ⟨B,hB,hn⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨B,hB,orthogonal ρ χ h hB,nondegenerate_of_polarization ρ χ hd F hF hB hn,hn⟩

end BKPairing
#print axioms BKPairing.blockEquiv
#print axioms BKPairing.finrank_twice
#print axioms BKPairing.obstruction
#print axioms BKPairing.symplectic_line
#print axioms BKPairing.orthogonal
#print axioms BKPairing.exists_alternating

#print axioms BKPairing.nondegenerate_of_polarization
#print axioms BKPairing.exists_symplectic
#print axioms BKPairing.exists_orthogonal
