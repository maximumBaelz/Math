import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Tactic.Ring

/-!
# Descending a cyclotomic trace

If a primitive root ζ in a common overfield has ζ + ζ⁻¹ ∈ E, then the maximal
real subfield of the cyclotomic field embeds in E. The embedding extends to the
prescribed choice of ζ in the overfield. The proof uses paired evaluations at
the two conjugate roots, then descends their half-sum.
-/

noncomputable section
open NumberField Polynomial
namespace ESRealCyclotomic

variable {E Ω L : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω] [Algebra E Ω]
    [Field L] [NumberField L]

lemma quad_mul {z : Ω} {t : E} (hz : z ^ 2 = algebraMap E Ω t * z - 1) (a b c d : E) :
    (algebraMap E Ω a + algebraMap E Ω b * z) *
      (algebraMap E Ω c + algebraMap E Ω d * z) =
    algebraMap E Ω (a*c - b*d) + algebraMap E Ω (a*d + b*c + b*d*t) * z := by
  simp only [map_add, map_sub, map_mul]
  linear_combination (algebraMap E Ω b * algebraMap E Ω d) * hz

/-- At the two conjugate embeddings, every element has a linear presentation
with the same two coefficients in E. -/
lemma paired {l : L} (hl : Algebra.adjoin ℚ ({l} : Set L) = ⊤)
    (f g : L →+* Ω) {t : E} (hf : f l ^ 2 = algebraMap E Ω t * f l - 1)
    (hg : g l ^ 2 = algebraMap E Ω t * g l - 1) (x : L) :
    ∃ a b : E, f x = algebraMap E Ω a + algebraMap E Ω b * f l ∧
      g x = algebraMap E Ω a + algebraMap E Ω b * g l := by
  have hx : x ∈ Algebra.adjoin ℚ ({l} : Set L) := by rw [hl]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨0, 1, by simp, by simp⟩
  | algebraMap q =>
    exact ⟨algebraMap ℚ E q, 0, by simp,
      by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨a, b, h₁, h₂⟩ := ix
    obtain ⟨c, d, h₃, h₄⟩ := iy
    refine ⟨a+c, b+d, ?_, ?_⟩ <;> simp only [map_add, h₁, h₂, h₃, h₄] <;> ring
  | mul x y _ _ ix iy =>
    obtain ⟨a, b, h₁, h₂⟩ := ix
    obtain ⟨c, d, h₃, h₄⟩ := iy
    refine ⟨a*c-b*d, a*d+b*c+b*d*t, ?_, ?_⟩
    · rw [map_mul, h₁, h₃, quad_mul hf]
    · rw [map_mul, h₂, h₄, quad_mul hg]

lemma descend {l : L} (hl : Algebra.adjoin ℚ ({l} : Set L) = ⊤)
    (f g : L →+* Ω) {t : E} (ht : algebraMap E Ω t = f l + g l)
    (hu : f l * g l = 1) (x : L) (hx : f x = g x) :
    ∃ a : E, algebraMap E Ω a = f x := by
  have hf : f l ^ 2 = algebraMap E Ω t * f l - 1 := by
    rw [ht]
    linear_combination -hu
  have hg : g l ^ 2 = algebraMap E Ω t * g l - 1 := by
    rw [ht]
    linear_combination -hu
  obtain ⟨a,b,ha,hb⟩ := paired hl f g hf hg x
  refine ⟨(a + a + b*t) / 2, ?_⟩
  rw [map_div₀, map_ofNat, div_eq_iff (by norm_num : (2 : Ω) ≠ 0),
    map_add, map_add, map_mul, ht]
  linear_combination -ha - hb - hx

lemma factorRange {T : Type} [Field T] (f : T →+* Ω)
    (hf : ∀ x, ∃ a : E, algebraMap E Ω a = f x) :
    ∃ g : T →+* E, ∀ x, algebraMap E Ω (g x) = f x := by
  choose a ha using hf
  have inj := (algebraMap E Ω).injective
  exact ⟨{ toFun := a
           map_zero' := inj (by rw [ha, map_zero, map_zero])
           map_one' := inj (by rw [ha, map_one, map_one])
           map_add' := fun x y => inj (by rw [ha, map_add, map_add, ha, ha])
           map_mul' := fun x y => inj (by rw [ha, map_mul, map_mul, ha, ha]) }, ha⟩

open NumberField.IsCMField

/-- A trace of a primitive root in E determines a compatible embedding of the
maximal real cyclotomic subfield. No algebraic closure hypothesis on Ω is needed. -/
theorem realSubfieldEmbeddingWithMap {n : ℕ} [IsCyclotomicExtension {n} ℚ L]
    (hn : 2 < n) {ζ : Ω} (hz : IsPrimitiveRoot ζ n)
    {t : E} (ht : algebraMap E Ω t = ζ + ζ⁻¹)
    {l : L} (hl : IsPrimitiveRoot l n) :
    ∃ s : maximalRealSubfield L, (s : L) = l + l⁻¹ ∧
      ∃ (f : maximalRealSubfield L →+* E) (F : L →+* Ω),
        f s = t ∧ F l = ζ ∧ ∀ x : maximalRealSubfield L, algebraMap E Ω (f x) = F x := by
  have hn0 : 0 < n := by omega
  let : NeZero n := ⟨hn0.ne'⟩
  let : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {n}) ⟨n, rfl, hn⟩
  let σ := complexConj L
  have hσ : σ l = l⁻¹ := by
    let φ := Classical.choice (inferInstance : Nonempty (L →+* ℂ))
    apply φ.injective
    rw [map_inv₀]
    exact (complexEmbedding_complexConj L φ l).trans
      (Complex.inv_eq_conj ((hl.map_of_injective φ.injective).norm'_eq_one hn0.ne')).symm
  have hs : l + l⁻¹ ∈ maximalRealSubfield L := by
    apply (complexConj_eq_self_iff L _).mp
    change σ (l + l⁻¹) = _
    rw [map_add, map_inv₀, hσ, inv_inv, add_comm]
  let s : maximalRealSubfield L := ⟨l + l⁻¹, hs⟩
  let e := hl.embeddingsEquivPrimitiveRoots Ω (cyclotomic.irreducible_rat hn0)
  let z : primitiveRoots n Ω := ⟨ζ, (mem_primitiveRoots hn0).mpr hz⟩
  let f := (e.symm z).toRingHom
  let g := f.comp σ.toAlgHom.toRingHom
  have hf : f l = ζ := congrArg Subtype.val (e.apply_symm_apply z)
  have hg : g l = ζ⁻¹ := by
    change f (σ l) = _
    rw [hσ, map_inv₀, hf]
  have hp : f l * g l = 1 := by
    rw [hf, hg, mul_inv_cancel₀ (hz.ne_zero hn0.ne')]
  have htr : algebraMap E Ω t = f l + g l := by rw [hf, hg, ht]
  have hfix (x : maximalRealSubfield L) : f x = g x := by
    change f x = f (complexConj L x)
    rw [complexConj_apply_eq_self]
  have ha := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hl
  obtain ⟨u, hu⟩ := factorRange (E := E) (f.comp (maximalRealSubfield L).subtype)
    (fun x => descend ha f g htr hp x (hfix x))
  refine ⟨s, rfl, u, f, (algebraMap E Ω).injective ?_, hf, hu⟩
  rw [hu]
  change f (l + l⁻¹) = _
  rw [map_add, map_inv₀, hf, ht]

/-- The trace gives the desired copy of the real subfield in the coefficient field. -/
theorem realSubfieldEmbedding {n : ℕ} [IsCyclotomicExtension {n} ℚ L]
    (hn : 2 < n) {ζ : Ω} (hz : IsPrimitiveRoot ζ n)
    {t : E} (ht : algebraMap E Ω t = ζ + ζ⁻¹)
    {l : L} (hl : IsPrimitiveRoot l n) :
    ∃ s : maximalRealSubfield L, (s : L) = l + l⁻¹ ∧
      ∃ f : maximalRealSubfield L →+* E, f s = t := by
  obtain ⟨s, hs, f, _, hf, _, _⟩ := realSubfieldEmbeddingWithMap hn hz ht hl
  exact ⟨s, hs, f, hf⟩

end ESRealCyclotomic

