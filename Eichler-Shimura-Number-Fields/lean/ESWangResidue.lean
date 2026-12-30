import Mathlib

/-!
# Fixed roots from simple reduction

A residue root of an N-th power equation with unit derivative picks a unique
root upstairs. The decomposition group preserves this choice.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace NumberFieldES.Wang
open NumberField Filter Topology IsDedekindDomain
open scoped Classical Pointwise
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

private theorem eq_of_residue {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) [P.IsPrime] {a b t : R}
    (ha : a ^ N = t) (hb : b ^ N = t) (ht : t ∉ P) (hn : (N : R) ∉ P) (he : a - b ∈ P) : a = b := by
  by_contra h
  have hsum := geom_sum₂_mul a b N
  rw [ha,hb,sub_self] at hsum
  have hzero := (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr h)
  have hh := congrArg (Ideal.Quotient.mk P) hzero
  have hba : Ideal.Quotient.mk P b ≠ 0 := by
    intro hb'
    have he : Ideal.Quotient.mk P t = 0 := by
      rw [← hb,map_pow,hb',zero_pow]
      intro hn'
      subst N
      simp at hn
    exact ht (Ideal.Quotient.eq_zero_iff_mem.mp he)
  simp only [map_sum,map_pow,map_mul,map_zero,Ideal.Quotient.eq.mpr he,geom_sum₂_self] at hh
  have hn' : (N : R ⧸ P) ≠ 0 := by
    rw [←map_natCast (Ideal.Quotient.mk P)]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  exact mul_ne_zero hn' (pow_ne_zero _ hba) hh

private theorem residue_root (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (P : Ideal (𝓞 L)) [P.IsPrime] (a t : 𝓞 L) (hn : 0 < N) (he : a ^ N - t ∈ P) :
    ∃ z : 𝓞 L, z ^ N = t ∧ a - z ∈ P := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L N
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : L) hn
  let y : 𝓞 L := ⟨z, IsIntegral.of_pow hn (hz.symm ▸ t.property)⟩
  have hy : y ^ N = t := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact hz
  have h := congrArg (Polynomial.evalRingHom a)
    (X_pow_sub_C_eq_prod hζ.toInteger_isPrimitiveRoot hn hy)
  simp only [map_pow,map_sub,map_prod,Polynomial.coe_evalRingHom,Polynomial.eval_X,Polynomial.eval_C] at h
  rw [h] at he
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp he
  exact ⟨_, by rw [mul_pow,←pow_mul,Nat.mul_comm i N, pow_mul,hζ.toInteger_isPrimitiveRoot.pow_eq_one,
    one_pow,one_mul,hy],hi⟩


theorem good_residue_lift (L : Type) [Field L] [Algebra K L] [CharZero L] [IsAlgClosed L]
    (p : Ideal (𝓞 K)) (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p]
    (g : Gal(L/K)) (hg : g ∈ MulAction.stabilizer Gal(L/K) P)
    {a t : 𝓞 K} (hn : 0 < N) (hn' : (N : 𝓞 K) ∉ p) (ht : t ∉ p) (he : a ^ N - t ∈ p) :
    ∃ z : L, z ^ N = algebraMap K L (t:K) ∧ g z = z := by
  let i := algebraMap (𝓞 K) (𝓞 L)
  have h := (Ideal.mem_of_liesOver P p _).mp he
  rw [map_sub,map_pow] at h
  obtain ⟨z,hz,hy⟩ := residue_root L P _ _ hn h
  have htn : i t ∉ P := mt (Ideal.mem_of_liesOver P p _).mpr ht
  have hnn : (N : 𝓞 L) ∉ P := by
    rw [←map_natCast i]
    exact mt (Ideal.mem_of_liesOver P p _).mpr hn'
  have hz' : (g • z) ^ N = i t := by
    change (RingOfIntegers.mapAlgEquiv g z) ^ N = _
    rw [←map_pow,hz,AlgEquiv.commutes]
  have hg' : g • P = P := hg
  have h' := Ideal.smul_mem_pointwise_smul g _ P hy
  rw [hg',smul_sub] at h'
  have hfix : g • (i a) = i a := (RingOfIntegers.mapAlgEquiv g).commutes a
  rw [hfix] at h'
  change i a - z ∈ P at hy
  have hg'' : z = g • z := eq_of_residue P hz hz' htn hnn (by
    simpa only [sub_sub_sub_cancel_left] using P.sub_mem h' hy)
  refine ⟨z,?_,?_⟩
  · have he := congrArg (algebraMap (𝓞 L) L) hz
    rw [map_pow] at he
    exact he
  · exact congrArg (algebraMap (𝓞 L) L) hg''.symm

end NumberFieldES.Wang

