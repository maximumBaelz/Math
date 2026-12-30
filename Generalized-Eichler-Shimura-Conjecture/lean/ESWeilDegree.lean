import ESWeilData

/-!
# Arithmetic and geometric Frobenius on the original Weil group

The powers on the residue field of the full ring of algebraic integers
are distinct. A root of X^a - (X^b + 1) separates them for a > b.
This proves uniqueness of the degree directly from its definition.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField Polynomial
open CharactersWithLocalConditions (G Zb Qb IsFrob)
open WeilDeligneTheory (Pt IsDeg deg Phi)
open GaloisComparison (qq)
attribute [-instance] WeilDeligneTheory.Pt.instNumberFieldSubtypeQbMemFldK
attribute [-instance] ShtukaTheory.instIsAlgClosureRatQbar
attribute [-instance] SymmetricPowerDeduction.GlobalParameters₂.instIsGaloisRatOm
namespace NumberFieldES.Ramification

local instance : IsGalois ℚ Qb := absolute_galois
local instance degField (x : Pt) : NumberField x.k where
  to_finiteDimensional := x.fd

private theorem exponent_distinguished {a b : ℕ} (h : b < a) :
    ∃ z : Zb, z ^ a - z ^ b = 1 := by
  let p : ℤ[X] := X ^ a - (X ^ b + 1)
  have hd : (X ^ b + 1 : ℤ[X]).degree < a := by
    apply lt_of_le_of_lt (degree_add_le _ _)
    rw [degree_X_pow, degree_one]
    exact max_lt (by exact_mod_cast h) (by exact_mod_cast Nat.zero_lt_of_lt h)
  have hm : p.Monic := monic_X_pow_sub hd
  have hne : p.degree ≠ 0 := by
    unfold p
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast (Nat.zero_lt_of_lt h).ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero Qb p hne
  refine ⟨⟨z,p,hm,hz⟩, ?_⟩
  apply RingOfIntegers.coe_injective
  change z ^ a - z ^ b = (1 : Qb)
  simp only [p, map_sub, map_pow, aeval_X, map_add, map_one] at hz
  exact sub_eq_iff_eq_add.mpr ((sub_eq_zero.mp hz).trans (add_comm _ _))

private theorem residue_exponent_unique (x : Pt) {a b : ℕ}
    (h : ∀ z : Zb, z ^ a - z ^ b ∈ x.P) : a = b := by
  have le {u v : ℕ} (he : ∀ z : Zb, z ^ u - z ^ v ∈ x.P) : u ≤ v := by
    by_contra! hv
    obtain ⟨z,hz⟩ := exponent_distinguished hv
    exact x.max.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hz ▸ he z))
  exact le_antisymm (le h) (le (fun z => by simpa using x.P.neg_mem (h z)))

theorem degree_eq (x : Pt) {F : G} {n : ℤ} (hF : IsDeg x.k x.P F n) :
    deg x.k x.P F = n := by
  have he : IsDeg x.k x.P F (deg x.k x.P F) := Classical.epsilon_spec ⟨n,hF⟩
  obtain ⟨_,a,b,hab,h⟩ := he
  obtain ⟨_,c,d,hcd,k⟩ := hF
  have hq : 1 < qq x.k x.P := by
    unfold qq
    rw [x.ov]
    exact Finite.one_lt_card
  have ha : a+d = c+b := by
    apply Nat.pow_right_injective hq
    change qq x.k x.P ^ (a+d) = qq x.k x.P ^ (c+b)
    apply residue_exponent_unique x
    intro z
    have hu := Ideal.Quotient.eq.mpr (h z)
    have hv := Ideal.Quotient.eq.mpr (k z)
    apply Ideal.Quotient.eq.mp
    rw [pow_add, pow_add, pow_mul, pow_mul, map_pow _ _ (qq x.k x.P ^ d),
      map_pow _ _ (qq x.k x.P ^ b), ← hu, ← hv, map_pow, map_pow,
      ← pow_mul, ← pow_mul, mul_comm (qq x.k x.P ^ b)]
  omega

theorem deg_inverse_frob (x : Pt) {F : G} (hF : IsFrob x.k x.P F) :
    deg x.k x.P F⁻¹ = -1 := by
  apply degree_eq x
  refine ⟨Subgroup.inv_mem _ hF.1,0,1,by simp,?_⟩
  intro z
  simpa [qq] using x.P.neg_mem (hF.2 (F⁻¹ • z))

theorem exists_inverse_frob (x : Pt) :
    ∃ F : G, IsFrob x.k x.P F ∧ deg x.k x.P F⁻¹ = -1 := by
  let _ := x.max
  let _ : IsGalois x.k Qb := IsGalois.tower_top_of_isGalois ℚ x.k Qb
  obtain ⟨σ, hs⟩ := Frobenius.exists_at_prime (K := x.k) x.P
  let F : G := σ.restrictScalars ℚ
  have hF : IsFrob x.k x.P F :=
    ⟨(x.k.mem_fixingSubgroup_iff _).mpr (fun a ha => σ.commutes ⟨a, ha⟩), hs⟩
  exact ⟨F,hF,deg_inverse_frob x hF⟩

theorem canonical_geometric (x : Pt) :
    IsFrob x.k x.P (Phi x.k x.P)⁻¹ ∧ Phi x.k x.P ∈ x.W ∧ deg x.k x.P (Phi x.k x.P) = -1 := by
  obtain ⟨F,hF,_⟩ := exists_inverse_frob x
  have hf : IsFrob x.k x.P (Classical.epsilon (IsFrob x.k x.P)) := Classical.epsilon_spec ⟨F,hF⟩
  unfold Phi
  exact ⟨by rwa [inv_inv], Subgroup.inv_mem _ (Subgroup.subset_closure hf), deg_inverse_frob x hf⟩

private theorem exists_degree (x : Pt) {w : G} (hw : w ∈ x.W) :
    ∃ n : ℤ, IsDeg x.k x.P w n := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    have h : IsFrob x.k x.P g := hg
    refine ⟨1,h.1,1,0,by simp,?_⟩
    simpa [qq] using h.2
  | one =>
    exact ⟨0,Subgroup.one_mem _,0,0,by simp,by simp⟩
  | inv g _ h =>
    obtain ⟨_,hg,a,b,_,he⟩ := h
    refine ⟨_,Subgroup.inv_mem _ hg,b,a,rfl,?_⟩
    intro z
    simpa using x.P.neg_mem (he (g⁻¹ • z))
  | mul g h _ _ hg hh =>
    obtain ⟨_,h1,a,b,_,he⟩ := hg
    obtain ⟨_,h2,c,d,_,hf⟩ := hh
    refine ⟨_,Subgroup.mul_mem _ h1 h2,a+c,b+d,rfl,?_⟩
    intro z
    have hu := Ideal.Quotient.eq.mpr (he (h • z))
    have hv := Ideal.Quotient.eq.mpr (hf z)
    apply Ideal.Quotient.eq.mp
    rw [mul_smul, pow_add, pow_add, pow_mul, map_pow, hu, map_pow, ← pow_mul,
      mul_comm (qq x.k x.P ^ a) (qq x.k x.P ^ d), pow_mul, ← map_pow _ _ (qq x.k x.P ^ d), hv,
      map_pow, ← pow_mul, mul_comm (qq x.k x.P ^ c), ← map_pow]

theorem geometric_iff (x : Pt) {w : G} (hw : w ∈ x.W) :
    deg x.k x.P w = -1 ↔ IsFrob x.k x.P w⁻¹ := by
  refine ⟨fun h => ?_, fun h => by simpa using deg_inverse_frob x h⟩
  obtain ⟨n,hn⟩ := exists_degree x hw
  have hd := degree_eq x hn
  obtain ⟨hg,a,b,hab,he⟩ := hn
  have hb : b = a+1 := by omega
  subst b
  refine ⟨Subgroup.inv_mem _ hg, ?_⟩
  intro z
  have hq : 0 < qq x.k x.P := by
    unfold qq
    rw [x.ov]
    exact Nat.card_pos
  have hpos := pow_pos hq a
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : Qb) hpos
  let t : Zb := ⟨y,IsIntegral.of_pow hpos (by rw [hy]; exact z.property)⟩
  have ht : t ^ (qq x.k x.P ^ a) = z := by
    apply RingOfIntegers.coe_injective
    exact hy
  have hh := x.P.neg_mem (he (w⁻¹ • t))
  rw [neg_sub, smul_inv_smul, ← smul_pow', ht, pow_succ, pow_mul, ht] at hh
  exact hh


/-- Traces on a rank two Weil representation in the two conventions. -/
theorem trace_geometric (x : Pt) {Ω : Type} [Field Ω]
    (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P Ω 2) (w : x.W) :
    (U.ρ w).trace = (U.ρ w).det * (U.ρ w⁻¹).trace := by
  calc
    _ = (U.ρ w).adjugate.trace := by
      simp [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two, add_comm]
    _ = ((U.ρ w).adjugate * U.ρ w * U.ρ w⁻¹).trace := by
      rw [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = _ := by
      rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]

theorem arithmetic_trace_lift (x : Pt) {Ω : Type} [Field Ω]
    (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P Ω 2) (w : x.W)
    (hw : deg x.k x.P w = -1) (ht : (U.ρ w).trace ≠ 0) :
    ∃ (F : G) (hF : IsFrob x.k x.P F),
      (U.ρ (⟨F, Subgroup.subset_closure hF⟩ : x.W)).trace ≠ 0 := by
  refine ⟨w.val⁻¹, (geometric_iff x w.property).mp hw, ?_⟩
  change (U.ρ w⁻¹).trace ≠ 0
  intro h
  apply ht
  rw [trace_geometric x U w, h, mul_zero]

end NumberFieldES.Ramification
#print axioms NumberFieldES.Ramification.degree_eq
#print axioms NumberFieldES.Ramification.deg_inverse_frob
#print axioms NumberFieldES.Ramification.exists_inverse_frob
#print axioms NumberFieldES.Ramification.canonical_geometric
#print axioms NumberFieldES.Ramification.geometric_iff
#print axioms NumberFieldES.Ramification.arithmetic_trace_lift