import ESWangClear
import ESWangResidue
import ESWangApprox
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NumberFieldES.Wang
open NumberField Filter Topology IsDedekindDomain
open WeilDeligneTheory (principalIdele₄)
open NumberFieldES.GoodReduction (Place)
open scoped Classical Pointwise
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

/-- Outside finitely many places, a power in the completion has a root in
the global algebraic closure fixed by the full decomposition group.
This uses only reduction of a polynomial with simple roots. -/
theorem lift_outside (u : Kˣ) {N : ℕ} (hn : 0 < N) :
    ∃ S : Finset (Place K), ∀ v ∉ S, (∃ b : (v.adicCompletion K)ˣ,
      b ^ N = eval v (principalIdele₄ K u)) →
    ∀ (P : Ideal (𝓞 (AlgebraicClosure K))) [P.IsPrime] [P.LiesOver v.asIdeal]
      (g : Gal(AlgebraicClosure K / K)), g ∈ MulAction.stabilizer Gal(AlgebraicClosure K / K) P →
      ∃ z : AlgebraicClosure K, z ^ N = algebraMap K (AlgebraicClosure K) u.val ∧ g z = z := by
  obtain ⟨S,d,A,hdA,hd,hS⟩ := clear_small u hn
  refine ⟨S,?_⟩
  intro v hv hb P _ _ g hg
  obtain ⟨hN,hA⟩ := hS v hv
  obtain ⟨b,hb⟩ := hb
  have hb' : b.val ^ N = FinitePlace.embedding v u.val := by
    rw [← Units.val_pow_eq_pow_val,hb]
    rfl
  have H : (FinitePlace.embedding v (algebraMap (𝓞 K) K d) * b.val) ^ N =
      FinitePlace.embedding v (algebraMap (𝓞 K) K A) := by
    rw [mul_pow,hb',←map_pow,←map_mul,hdA]
  obtain ⟨a,c,hc,ha⟩ := approx_root v hn H
  have hy : A * c ^ N ∉ v.asIdeal := by
    rw [v.isPrime.mul_mem_iff_mem_or_mem,v.isPrime.pow_mem_iff_mem N hn]
    exact not_or.mpr ⟨hA,hc⟩
  obtain ⟨z,hz,hfix⟩ := good_residue_lift (AlgebraicClosure K) v.asIdeal P g hg hn hN hy ha
  let i := algebraMap K (AlgebraicClosure K)
  let j := algebraMap (𝓞 K) K
  have hne : i (j d * j c) ≠ 0 := by
    have hc' : c ≠ 0 := fun h => hc (h.symm ▸ v.asIdeal.zero_mem)
    rw [map_ne_zero_iff i i.injective, mul_ne_zero_iff,
      map_ne_zero_iff j RingOfIntegers.coe_injective, map_ne_zero_iff j RingOfIntegers.coe_injective]
    exact ⟨hd,hc'⟩
  refine ⟨z / i (j d * j c),?_,?_⟩
  · rw [div_pow,hz,div_eq_iff (pow_ne_zero _ hne),← map_pow i,← map_mul i]
    apply congrArg i
    change j (A * c ^ N) = u.val * (j d * j c)^N
    change (j d)^N * u.val = j A at hdA
    rw [map_mul j,map_pow j,←hdA,mul_pow]
    ring
  · rw [map_div₀,hfix]
    exact congrArg (z / ·) (g.commutes _)

end NumberFieldES.Wang
#print axioms NumberFieldES.Wang.lift_outside

