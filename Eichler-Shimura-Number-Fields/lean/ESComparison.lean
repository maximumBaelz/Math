import ESFibre
import ESRealCyclotomic
import ESBrauerSymbol

/-!
# Lemma 4. From a cyclotomic trace to a stable matrix equivalence

The embedding determined by the trace identifies the parameter in the cyclic
algebra over the real subfield with the parameter in the geometric symbol.
The rational quaternion is extended twice using the tensor isomorphisms.
-/

set_option autoImplicit false
open NumberField IsCyclotomicExtension NumberFieldES.Brauer
open scoped TensorProduct
namespace NumberFieldES.Block

set_option maxHeartbeats 1200000 in
/-- Discharge the comparison needed by the common-fibre argument using
the general local invariant formulas and reciprocity. -/
theorem comparison_of_local_theory (E Ω : Type) [Field E] [NumberField E]
    [Field Ω] [CharZero Ω] [Algebra E Ω] {p f : ℕ} {a b : ℚ} {ha : a ≠ 0} {hb : b ≠ 0}
    (hp : p.Prime)
    (hlocal : ∀ n : ℕ, 2 < n → ∃ I : LocalTheory (CyclotomicField n ℚ),
      I.HamiltonAt p (symbolCSA a b ha hb)) :
    Comparison E Ω (symbolCSA a b ha hb) p f := by
  intro n c t ζ hn hshape hparam hζ ht ha' hb'
  let L := CyclotomicField n ℚ
  let T := maximalRealSubfield L
  have : NeZero n := ⟨by omega⟩
  have hcyc : IsCyclotomicExtension {n} ℚ L := by
    exact CyclotomicField.isCyclotomicExtension n ℚ
  have hl := zeta_spec n ℚ L
  obtain ⟨I, hH⟩ := hlocal n hn
  obtain ⟨s, hs, ι, hι⟩ := ESRealCyclotomic.realSubfieldEmbedding hn hζ ht hl
  let : Algebra T E := ι.toAlgebra
  have he : algebraMap T E s = t := hι
  have hparam' : Parameter n p f c := hparam
  have hs' := symbol_nonzero L hn hl hs
  have hc : -(c : T) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (hparam'.positive hp).ne')
  have hB := symbol_cyclic L hn hl hs hs' hc
  have ea : algebraMap T E (s ^ 2 - 4) = t ^ 2 - 4 := by rw [map_sub, map_pow, he, map_ofNat]
  have eb : algebraMap T E (-(c : T)) = -(c : E) := by rw [map_neg, map_natCast]
  let eC := changeSymbol hs' hc ha' hb' ea eb
  let eR := extendIso E a b ha hb
  let eHT := extendIso T a b ha hb
  exact ⟨extendSymbol E a b ha hb, ⟨eR⟩,
    compare_over_E L I hp hn hshape hparam' hB hH eHT eC eR⟩

end NumberFieldES.Block

#print axioms NumberFieldES.Block.comparison_of_local_theory
